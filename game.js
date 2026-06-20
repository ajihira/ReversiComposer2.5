(function () {
  'use strict';

  const EMPTY = 0;
  const BLACK = 1;
  const WHITE = 2;
  const SIZE = 8;
  const DIRS = [
    [-1, -1], [-1, 0], [-1, 1],
    [0, -1],           [0, 1],
    [1, -1],  [1, 0],  [1, 1]
  ];

  const CORNER_POS = new Set([0, 7, 56, 63]);
  const CORNER_ADJ = new Set([1, 8, 9, 6, 14, 15, 48, 49, 57, 54, 55, 62]);
  const EDGE_INDICES = (() => {
    const s = new Set();
    for (let i = 0; i < 8; i++) {
      s.add(i);
      s.add(63 - i);
      s.add(i * 8);
      s.add(i * 8 + 7);
    }
    CORNER_POS.forEach((c) => s.delete(c));
    return s;
  })();

  const LEVEL_CONFIG = {
    1: { depth: 1, noise: 0.55, randomPick: 0.4 },
    2: { depth: 2, noise: 0.35, randomPick: 0.15 },
    3: { depth: 4, noise: 0.12, randomPick: 0.05 },
    4: { depth: 6, noise: 0.04, randomPick: 0 },
    5: { depth: 8, noise: 0, randomPick: 0 }
  };

  let board = [];
  let currentPlayer = BLACK;
  let humanColor = BLACK;
  let cpuColor = WHITE;
  let cpuLevel = 3;
  let gameActive = false;
  let isThinking = false;
  let history = [];
  let moveRecords = [];
  let cpuThinkTimes = [];
  let totalCpuThinkMs = 0;
  let passStreak = 0;

  const setupPanel = document.getElementById('setup-panel');
  const gamePanel = document.getElementById('game-panel');
  const resultPanel = document.getElementById('result-panel');
  const boardEl = document.getElementById('board');
  const turnLabel = document.getElementById('turn-label');
  const scoreLabel = document.getElementById('score-label');
  const lastThinkLabel = document.getElementById('last-think-label');
  const totalThinkLabel = document.getElementById('total-think-label');
  const messageEl = document.getElementById('message');
  const btnUndo = document.getElementById('btn-undo');
  const btnPass = document.getElementById('btn-pass');
  const btnStart = document.getElementById('btn-start');
  const btnRestart = document.getElementById('btn-restart');
  const btnPlayAgain = document.getElementById('btn-play-again');
  const btnKifu = document.getElementById('btn-kifu');
  const btnCopyKifu = document.getElementById('btn-copy-kifu');
  const kifuDialog = document.getElementById('kifu-dialog');
  const kifuText = document.getElementById('kifu-text');
  const resultText = document.getElementById('result-text');
  const resultThinkTotal = document.getElementById('result-think-total');
  const devMetricsEl = document.getElementById('dev-metrics');

  function idx(r, c) {
    return r * SIZE + c;
  }

  function inBounds(r, c) {
    return r >= 0 && r < SIZE && c >= 0 && c < SIZE;
  }

  function opponent(p) {
    return p === BLACK ? WHITE : BLACK;
  }

  function createInitialBoard() {
    const b = Array(SIZE * SIZE).fill(EMPTY);
    b[idx(3, 3)] = WHITE;
    b[idx(3, 4)] = BLACK;
    b[idx(4, 3)] = BLACK;
    b[idx(4, 4)] = WHITE;
    return b;
  }

  function cloneBoard(b) {
    return b.slice();
  }

  function countDiscs(b) {
    let black = 0;
    let white = 0;
    for (const cell of b) {
      if (cell === BLACK) black++;
      else if (cell === WHITE) white++;
    }
    return { black, white };
  }

  function getFlips(b, r, c, player) {
    if (b[idx(r, c)] !== EMPTY) return null;
    const opp = opponent(player);
    const flips = [];

    for (const [dr, dc] of DIRS) {
      const line = [];
      let nr = r + dr;
      let nc = c + dc;
      while (inBounds(nr, nc) && b[idx(nr, nc)] === opp) {
        line.push(idx(nr, nc));
        nr += dr;
        nc += dc;
      }
      if (line.length > 0 && inBounds(nr, nc) && b[idx(nr, nc)] === player) {
        flips.push(...line);
      }
    }
    return flips.length ? flips : null;
  }

  function getLegalMoves(b, player) {
    const moves = [];
    for (let r = 0; r < SIZE; r++) {
      for (let c = 0; c < SIZE; c++) {
        const flips = getFlips(b, r, c, player);
        if (flips) moves.push({ r, c, flips });
      }
    }
    return moves;
  }

  function applyMove(b, move, player) {
    const next = cloneBoard(b);
    next[idx(move.r, move.c)] = player;
    for (const i of move.flips) next[i] = player;
    return next;
  }

  function hasLegalMove(b, player) {
    return getLegalMoves(b, player).length > 0;
  }

  function evaluateBoard(b, player) {
    const opp = opponent(player);
    let score = 0;
    let myMobility = 0;
    let oppMobility = 0;
    let myCorners = 0;
    let oppCorners = 0;
    let empty = 0;

    for (let i = 0; i < SIZE * SIZE; i++) {
      const cell = b[i];
      if (cell === EMPTY) {
        empty++;
        continue;
      }
      const sign = cell === player ? 1 : -1;

      if (CORNER_POS.has(i)) {
        score += 120 * sign;
        if (cell === player) myCorners++;
        else oppCorners++;
      } else if (CORNER_ADJ.has(i)) {
        score -= 22 * sign;
      } else if (EDGE_INDICES.has(i)) {
        score += 8 * sign;
      } else {
        score += 1 * sign;
      }
    }

    const myMoves = getLegalMoves(b, player).length;
    const oppMoves = getLegalMoves(b, opp).length;
    myMobility = myMoves;
    oppMobility = oppMoves;
    score += (myMobility - oppMobility) * 6;

    const total = SIZE * SIZE - empty;
    if (total > 50) {
      const myCount = b.filter((x) => x === player).length;
      const oppCount = b.filter((x) => x === opp).length;
      score -= (myCount - oppCount) * 2;
    } else if (total > 40) {
      const myCount = b.filter((x) => x === player).length;
      const oppCount = b.filter((x) => x === opp).length;
      score += (myCount - oppCount) * 0.5;
    } else {
      const myCount = b.filter((x) => x === player).length;
      const oppCount = b.filter((x) => x === opp).length;
      score += (myCount - oppCount) * 4;
    }

    return score;
  }

  function moveOrderScore(move) {
    const i = idx(move.r, move.c);
    if (CORNER_POS.has(i)) return 1000;
    if (EDGE_INDICES.has(i)) return 100;
    if (CORNER_ADJ.has(i)) return -50;
    return 0;
  }

  function minimax(b, depth, alpha, beta, maximizing, aiPlayer, cfg) {
    const turn = maximizing ? aiPlayer : opponent(aiPlayer);
    const moves = getLegalMoves(b, turn);

    if (depth === 0 || moves.length === 0) {
      const passOpp = !hasLegalMove(b, opponent(turn));
      if (moves.length === 0 && passOpp) {
        const { black, white } = countDiscs(b);
        const diff = (aiPlayer === BLACK ? black - white : white - black);
        return diff > 0 ? 10000 + diff : diff < 0 ? -10000 + diff : 0;
      }
      if (moves.length === 0) {
        return minimax(b, depth - 1, alpha, beta, !maximizing, aiPlayer, cfg);
      }
      return evaluateBoard(b, aiPlayer);
    }

    moves.sort((a, b2) => moveOrderScore(b2) - moveOrderScore(a));

    if (maximizing) {
      let best = -Infinity;
      for (const m of moves) {
        const child = applyMove(b, m, turn);
        const val = minimax(child, depth - 1, alpha, beta, false, aiPlayer, cfg);
        best = Math.max(best, val);
        alpha = Math.max(alpha, val);
        if (beta <= alpha) break;
      }
      return best;
    }

    let best = Infinity;
    for (const m of moves) {
      const child = applyMove(b, m, turn);
      const val = minimax(child, depth - 1, alpha, beta, true, aiPlayer, cfg);
      best = Math.min(best, val);
      beta = Math.min(beta, val);
      if (beta <= alpha) break;
    }
    return best;
  }

  function chooseCpuMove(b, player, level) {
    const cfg = LEVEL_CONFIG[level];
    const moves = getLegalMoves(b, player);
    if (moves.length === 0) return null;

    if (Math.random() < cfg.randomPick) {
      const ranked = moves.map((m) => {
        const child = applyMove(b, m, player);
        return { m, score: evaluateBoard(child, player) };
      });
      ranked.sort((a, b2) => b2.score - a.score);
      const top = ranked.slice(0, Math.max(2, Math.ceil(moves.length * 0.4)));
      return top[Math.floor(Math.random() * top.length)].m;
    }

    let bestMove = moves[0];
    let bestScore = -Infinity;
    const scored = [];

    moves.sort((a, b2) => moveOrderScore(b2) - moveOrderScore(a));

    for (const m of moves) {
      const child = applyMove(b, m, player);
      let val = minimax(child, cfg.depth - 1, -Infinity, Infinity, false, player, cfg);
      if (cfg.noise > 0) val += (Math.random() - 0.5) * cfg.noise * 80;
      scored.push({ m, val });
      if (val > bestScore) {
        bestScore = val;
        bestMove = m;
      }
    }

    if (cfg.noise > 0.2 && scored.length > 1) {
      scored.sort((a, b2) => b2.val - a.val);
      const pickFrom = Math.min(3, scored.length);
      return scored[Math.floor(Math.random() * pickFrom)].m;
    }

    return bestMove;
  }

  function coordLabel(r, c) {
    return String.fromCharCode(97 + c) + (r + 1);
  }

  function pushHistory() {
    history.push({
      board: cloneBoard(board),
      currentPlayer,
      moveRecords: moveRecords.slice(),
      cpuThinkTimes: cpuThinkTimes.slice(),
      totalCpuThinkMs,
      passStreak
    });
    btnUndo.disabled = history.length === 0;
  }

  function saveSnapshot() {
    pushHistory();
  }

  function applySnapshot(snap) {
    board = snap.board;
    currentPlayer = snap.currentPlayer;
    moveRecords = snap.moveRecords;
    cpuThinkTimes = snap.cpuThinkTimes;
    totalCpuThinkMs = snap.totalCpuThinkMs;
    passStreak = snap.passStreak;
  }

  /** 人間の手番になるまで戻す（人間の最後の着手＋CPU応手をまとめて取り消す） */
  function undoToHumanTurn() {
    if (history.length === 0) return;
    do {
      applySnapshot(history.pop());
    } while (history.length > 0 && currentPlayer !== humanColor);
    btnUndo.disabled = history.length === 0;
    render();
    updateUI();
    messageEl.textContent = '1手戻しました。';
  }

  function recordMove(player, r, c, thinkMs) {
    const colorName = player === BLACK ? '黒' : '白';
    const rec = {
      ply: moveRecords.length + 1,
      player,
      colorName,
      coord: coordLabel(r, c),
      thinkMs: thinkMs != null ? thinkMs : null
    };
    moveRecords.push(rec);
  }

  function render() {
    boardEl.innerHTML = '';
    const legal = gameActive && !isThinking && currentPlayer === humanColor
      ? getLegalMoves(board, humanColor)
      : [];
    const legalSet = new Set(legal.map((m) => idx(m.r, m.c)));

    for (let r = 0; r < SIZE; r++) {
      for (let c = 0; c < SIZE; c++) {
        const cell = document.createElement('div');
        cell.className = 'cell';
        cell.dataset.row = r;
        cell.dataset.col = c;
        const i = idx(r, c);
        if (board[i] === BLACK) {
          const d = document.createElement('span');
          d.className = 'disc black';
          cell.appendChild(d);
        } else if (board[i] === WHITE) {
          const d = document.createElement('span');
          d.className = 'disc white';
          cell.appendChild(d);
        } else if (legalSet.has(i)) {
          cell.classList.add('playable');
          cell.addEventListener('click', onCellClick);
        }
        boardEl.appendChild(cell);
      }
    }
  }

  function updateUI() {
    const { black, white } = countDiscs(board);
    scoreLabel.textContent = `黒 ${black} - 白 ${white}`;
    const turnName = currentPlayer === BLACK ? '黒' : '白';
    const who = currentPlayer === humanColor ? 'あなた' : 'CPU';
    turnLabel.textContent = `手番: ${turnName}（${who}）`;

    const last = cpuThinkTimes.length ? cpuThinkTimes[cpuThinkTimes.length - 1] : null;
    lastThinkLabel.textContent = last != null
      ? `直近CPU思考: ${last} ms`
      : '直近CPU思考: —';
    totalThinkLabel.textContent = `CPU合計思考: ${totalCpuThinkMs} ms`;

    const humanMoves = getLegalMoves(board, humanColor);
    const canPass = gameActive && !isThinking && currentPlayer === humanColor
      && humanMoves.length === 0
      && hasLegalMove(board, cpuColor);
    btnPass.disabled = !canPass;
  }

  function setMessage(msg) {
    messageEl.textContent = msg;
  }

  function endGame() {
    gameActive = false;
    const { black, white } = countDiscs(board);
    let text;
    if (black > white) text = `黒の勝ち（${black} - ${white}）`;
    else if (white > black) text = `白の勝ち（${white} - ${black}）`;
    else text = `引き分け（${black} - ${white}）`;

    const humanWin =
      (humanColor === BLACK && black > white) ||
      (humanColor === WHITE && white > black);
    const humanLose =
      (humanColor === BLACK && black < white) ||
      (humanColor === WHITE && white < black);

    let outcome;
    if (black === white) outcome = '引き分けです。';
    else if (humanWin) outcome = 'あなたの勝ちです！';
    else if (humanLose) outcome = 'CPUの勝ちです。';
    else outcome = text;

    gamePanel.classList.add('hidden');
    resultPanel.classList.remove('hidden');
    resultText.textContent = `${text} — ${outcome}`;
    resultThinkTotal.textContent = `CPU合計思考時間: ${totalCpuThinkMs} ms`;
    devMetricsEl.innerHTML = formatDevMetrics();
  }

  function formatDevMetrics() {
    const m = window.DEV_METRICS || {};
    const endIso = m.codingEndIso || new Date().toISOString();
    const start = new Date(m.codingStartIso).getTime();
    const end = new Date(endIso).getTime();
    const codingMs = Math.max(0, end - start);
    const sec = (codingMs / 1000).toFixed(1);
    const tokens = m.estimatedTokens != null ? m.estimatedTokens.toLocaleString() : '（記録中）';
    return [
      '<strong>開発記録</strong>',
      `コーディング時間: ${sec} 秒（${codingMs} ms）`,
      `使用トークン数（推定）: ${tokens}`,
      m.agentNote ? `備考: ${m.agentNote}` : ''
    ].filter(Boolean).join('<br>');
  }

  function checkGameOver() {
    const blackCan = hasLegalMove(board, BLACK);
    const whiteCan = hasLegalMove(board, WHITE);
    if (!blackCan && !whiteCan) {
      endGame();
      return true;
    }
    return false;
  }

  function advanceTurn() {
    currentPlayer = opponent(currentPlayer);
    if (!hasLegalMove(board, currentPlayer)) {
      if (!hasLegalMove(board, opponent(currentPlayer))) {
        checkGameOver();
        return false;
      }
      setMessage(`${currentPlayer === BLACK ? '黒' : '白'}はパス。`);
      currentPlayer = opponent(currentPlayer);
      passStreak++;
    } else {
      passStreak = 0;
    }
    return true;
  }

  function playMove(r, c, player, thinkMs) {
    const moves = getLegalMoves(board, player);
    const move = moves.find((m) => m.r === r && m.c === c);
    if (!move) return false;

    saveSnapshot();
    board = applyMove(board, move, player);
    recordMove(player, r, c, player === cpuColor ? thinkMs : null);
    render();
    updateUI();

    if (!advanceTurn()) return true;
    render();
    updateUI();
    scheduleCpuIfNeeded();
    return true;
  }

  function doPass(player) {
    if (hasLegalMove(board, player)) return false;
    saveSnapshot();
    moveRecords.push({
      ply: moveRecords.length + 1,
      player,
      colorName: player === BLACK ? '黒' : '白',
      coord: 'pass',
      thinkMs: null
    });
    setMessage(`${player === BLACK ? '黒' : '白'}がパスしました。`);
    currentPlayer = opponent(currentPlayer);
    if (checkGameOver()) return true;
    if (!hasLegalMove(board, currentPlayer)) {
      checkGameOver();
      return true;
    }
    render();
    updateUI();
    scheduleCpuIfNeeded();
    return true;
  }

  function scheduleCpuIfNeeded() {
    if (!gameActive) return;
    if (currentPlayer === cpuColor) {
      isThinking = true;
      render();
      updateUI();
      setTimeout(cpuTurn, 30);
    } else {
      isThinking = false;
      render();
      updateUI();
      if (!hasLegalMove(board, humanColor) && hasLegalMove(board, cpuColor)) {
        setMessage('合法手がありません。パスしてください。');
      } else {
        setMessage('あなたの手番です。');
      }
    }
  }

  function cpuTurn() {
    if (!gameActive || currentPlayer !== cpuColor) {
      isThinking = false;
      return;
    }

    const t0 = performance.now();
    const move = chooseCpuMove(board, cpuColor, cpuLevel);
    const elapsed = Math.round(performance.now() - t0);

    if (!move) {
      isThinking = false;
      doPass(cpuColor);
      return;
    }

    saveSnapshot();
    cpuThinkTimes.push(elapsed);
    totalCpuThinkMs += elapsed;
    lastThinkLabel.textContent = `直近CPU思考: ${elapsed} ms`;
    totalThinkLabel.textContent = `CPU合計思考: ${totalCpuThinkMs} ms`;

    board = applyMove(board, move, cpuColor);
    recordMove(cpuColor, move.r, move.c, elapsed);
    isThinking = false;

    if (!advanceTurn()) return;
    render();
    updateUI();
    scheduleCpuIfNeeded();
  }

  function onCellClick(e) {
    if (!gameActive || isThinking || currentPlayer !== humanColor) return;
    const cell = e.currentTarget;
    const r = Number(cell.dataset.row);
    const c = Number(cell.dataset.col);
    playMove(r, c, humanColor, null);
  }

  function buildKifuText() {
    const lines = [];
    lines.push('=== リバーシ棋譜 ===');
    lines.push(`日時: ${new Date().toLocaleString('ja-JP')}`);
    lines.push(`人間: ${humanColor === BLACK ? '黒' : '白'} / CPU: Lv${cpuLevel}`);
    lines.push(`結果: ${resultText.textContent || '対局中'}`);
    lines.push(`CPU合計思考: ${totalCpuThinkMs} ms`);
    lines.push('');
    lines.push('手数 | 手 | 座標 | CPU思考(ms)');
    lines.push('-----|-----|------|-------------');
    for (const rec of moveRecords) {
      const think = rec.thinkMs != null ? String(rec.thinkMs) : '-';
      lines.push(
        `${String(rec.ply).padStart(4)} | ${rec.colorName} | ${rec.coord.padEnd(4)} | ${think}`
      );
    }
    lines.push('');
    lines.push('座標: a1=左上, h8=右下');
    return lines.join('\n');
  }

  function startGame() {
    humanColor = document.querySelector('input[name="human-color"]:checked').value === 'black'
      ? BLACK : WHITE;
    cpuColor = opponent(humanColor);
    cpuLevel = Number(document.querySelector('input[name="cpu-level"]:checked').value);

    board = createInitialBoard();
    currentPlayer = BLACK;
    gameActive = true;
    isThinking = false;
    history = [];
    moveRecords = [];
    cpuThinkTimes = [];
    totalCpuThinkMs = 0;
    passStreak = 0;

    setupPanel.classList.add('hidden');
    resultPanel.classList.add('hidden');
    gamePanel.classList.remove('hidden');
    btnUndo.disabled = true;

    render();
    updateUI();
    setMessage('対局を開始しました。');
    scheduleCpuIfNeeded();
  }

  btnStart.addEventListener('click', startGame);
  btnRestart.addEventListener('click', () => {
    gamePanel.classList.add('hidden');
    resultPanel.classList.add('hidden');
    setupPanel.classList.remove('hidden');
  });
  btnPlayAgain.addEventListener('click', () => {
    resultPanel.classList.add('hidden');
    setupPanel.classList.remove('hidden');
  });
  btnUndo.addEventListener('click', () => {
    if (isThinking) return;
    undoToHumanTurn();
    if (gameActive && currentPlayer === cpuColor) scheduleCpuIfNeeded();
  });
  btnPass.addEventListener('click', () => {
    if (currentPlayer === humanColor) doPass(humanColor);
  });
  btnKifu.addEventListener('click', () => {
    kifuText.value = buildKifuText();
    kifuDialog.showModal();
  });
  btnCopyKifu.addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(kifuText.value);
      setMessage('棋譜をクリップボードにコピーしました。');
    } catch {
      kifuText.select();
      setMessage('コピーに失敗しました。テキストを選択してコピーしてください。');
    }
  });

  board = createInitialBoard();
})();

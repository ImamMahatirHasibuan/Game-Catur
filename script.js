/* =========================================================================
   CATUR MODERN — script.js
   Vanilla JavaScript Chess Engine + AI (Minimax/Alpha-Beta) + UI Controller
   Tidak menggunakan framework / library eksternal.
   ========================================================================= */

'use strict';

/* ============================== KONSTANTA ============================== */

const PIECE_UNICODE = {
  w: { k:'♔', q:'♕', r:'♖', b:'♗', n:'♘', p:'♙' },
  b: { k:'♚', q:'♛', r:'♜', b:'♝', n:'♞', p:'♟' }
};

const PIECE_VALUE = { p:100, n:320, b:330, r:500, q:900, k:20000 };

// Piece-Square Tables sederhana untuk membantu evaluasi AI (perspektif putih, baris 0=rank8)
const PST = {
  p:[0,0,0,0,0,0,0,0, 50,50,50,50,50,50,50,50, 10,10,20,30,30,20,10,10,
     5,5,10,25,25,10,5,5, 0,0,0,20,20,0,0,0, 5,-5,-10,0,0,-10,-5,5,
     5,10,10,-20,-20,10,10,5, 0,0,0,0,0,0,0,0],
  n:[-50,-40,-30,-30,-30,-30,-40,-50, -40,-20,0,0,0,0,-20,-40,
     -30,0,10,15,15,10,0,-30, -30,5,15,20,20,15,5,-30,
     -30,0,15,20,20,15,0,-30, -30,5,10,15,15,10,5,-30,
     -40,-20,0,5,5,0,-20,-40, -50,-40,-30,-30,-30,-30,-40,-50],
  b:[-20,-10,-10,-10,-10,-10,-10,-20, -10,0,0,0,0,0,0,-10,
     -10,0,5,10,10,5,0,-10, -10,5,5,10,10,5,5,-10,
     -10,0,10,10,10,10,0,-10, -10,10,10,10,10,10,10,-10,
     -10,5,0,0,0,0,5,-10, -20,-10,-10,-10,-10,-10,-10,-20],
  r:[0,0,0,0,0,0,0,0, 5,10,10,10,10,10,10,5, -5,0,0,0,0,0,0,-5,
     -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5,
     -5,0,0,0,0,0,0,-5, 0,0,0,5,5,0,0,0],
  q:[-20,-10,-10,-5,-5,-10,-10,-20, -10,0,0,0,0,0,0,-10,
     -10,0,5,5,5,5,0,-10, -5,0,5,5,5,5,0,-5, 0,0,5,5,5,5,0,-5,
     -10,5,5,5,5,5,0,-10, -10,0,5,0,0,0,0,-10, -20,-10,-10,-5,-5,-10,-10,-20],
  k:[-30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30,
     -30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30,
     -20,-30,-30,-40,-40,-30,-30,-20, -10,-20,-20,-20,-20,-20,-20,-10,
     20,20,0,0,0,0,20,20, 20,30,10,0,0,10,30,20]
};

const FILES = ['a','b','c','d','e','f','g','h'];

/* ============================== CHESS ENGINE ============================== */
/**
 * Class ChessEngine bertanggung jawab penuh atas state papan dan aturan resmi catur:
 * gerakan legal, check/checkmate/stalemate, castling, en passant, promotion,
 * draw 50-move & threefold repetition, serta riwayat untuk PGN.
 */
class ChessEngine {
  constructor(){
    this.reset();
  }

  /** Mengatur ulang papan ke posisi awal standar */
  reset(){
    // board[0] = rank 8 (atas, hitam) ... board[7] = rank 1 (bawah, putih)
    this.board = this._initialBoard();
    this.turn = 'w';
    this.castling = { wK:true, wQ:true, bK:true, bQ:true };
    this.enPassant = null; // {row,col} target square
    this.halfmoveClock = 0;
    this.fullmoveNumber = 1;
    this.history = [];        // riwayat move (untuk PGN)
    this.positionCounts = {}; // untuk threefold repetition
    this.capturedByWhite = []; // bidak hitam yang dimakan putih
    this.capturedByBlack = [];
    this.gameOver = false;
    this.result = null; // 'checkmate','stalemate','draw50','repetition','resign','draw-agreed'
    this.winner = null;
    this._recordPosition();
  }

  _initialBoard(){
    const empty = () => Array(8).fill(null);
    const b = [empty(),empty(),empty(),empty(),empty(),empty(),empty(),empty()];
    const back = ['r','n','b','q','k','b','n','r'];
    for(let c=0;c<8;c++){
      b[0][c] = { type:back[c], color:'b' };
      b[1][c] = { type:'p', color:'b' };
      b[6][c] = { type:'p', color:'w' };
      b[7][c] = { type:back[c], color:'w' };
    }
    return b;
  }

  clone(){
    const e = Object.create(ChessEngine.prototype);
    e.board = this.board.map(row => row.map(cell => cell ? {...cell} : null));
    e.turn = this.turn;
    e.castling = {...this.castling};
    e.enPassant = this.enPassant ? {...this.enPassant} : null;
    e.halfmoveClock = this.halfmoveClock;
    e.fullmoveNumber = this.fullmoveNumber;
    e.history = this.history.slice();
    e.positionCounts = {...this.positionCounts};
    e.capturedByWhite = this.capturedByWhite.slice();
    e.capturedByBlack = this.capturedByBlack.slice();
    e.gameOver = this.gameOver;
    e.result = this.result;
    e.winner = this.winner;
    return e;
  }

  inBounds(r,c){ return r>=0 && r<8 && c>=0 && c<8; }
  pieceAt(r,c){ return this.board[r][c]; }
  opponent(color){ return color==='w' ? 'b':'w'; }

  /** Mengembalikan semua langkah pseudo-legal (belum dicek apakah membuat raja sendiri check) */
  _pseudoMoves(r,c){
    const piece = this.board[r][c];
    if(!piece) return [];
    const moves = [];
    const dirsStraight = [[-1,0],[1,0],[0,-1],[0,1]];
    const dirsDiag = [[-1,-1],[-1,1],[1,-1],[1,1]];
    const dirsAll = dirsStraight.concat(dirsDiag);

    const addSlide = (dirs) => {
      for(const [dr,dc] of dirs){
        let nr=r+dr, nc=c+dc;
        while(this.inBounds(nr,nc)){
          const target = this.board[nr][nc];
          if(!target){ moves.push({fr:r,fc:c,tr:nr,tc:nc}); }
          else{
            if(target.color !== piece.color) moves.push({fr:r,fc:c,tr:nr,tc:nc,capture:true});
            break;
          }
          nr+=dr; nc+=dc;
        }
      }
    };

    switch(piece.type){
      case 'p':{
        const dir = piece.color==='w' ? -1 : 1;
        const startRow = piece.color==='w' ? 6 : 1;
        const promoRow = piece.color==='w' ? 0 : 7;
        if(this.inBounds(r+dir,c) && !this.board[r+dir][c]){
          moves.push({fr:r,fc:c,tr:r+dir,tc:c,promotion:(r+dir===promoRow)});
          if(r===startRow && !this.board[r+2*dir][c]){
            moves.push({fr:r,fc:c,tr:r+2*dir,tc:c,doubleStep:true});
          }
        }
        for(const dc of [-1,1]){
          const nr=r+dir, nc=c+dc;
          if(!this.inBounds(nr,nc)) continue;
          const target = this.board[nr][nc];
          if(target && target.color!==piece.color){
            moves.push({fr:r,fc:c,tr:nr,tc:nc,capture:true,promotion:(nr===promoRow)});
          } else if(!target && this.enPassant && this.enPassant.row===nr && this.enPassant.col===nc){
            moves.push({fr:r,fc:c,tr:nr,tc:nc,capture:true,enPassantCapture:true});
          }
        }
        break;
      }
      case 'n':{
        const jumps = [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]];
        for(const [dr,dc] of jumps){
          const nr=r+dr, nc=c+dc;
          if(!this.inBounds(nr,nc)) continue;
          const target = this.board[nr][nc];
          if(!target) moves.push({fr:r,fc:c,tr:nr,tc:nc});
          else if(target.color!==piece.color) moves.push({fr:r,fc:c,tr:nr,tc:nc,capture:true});
        }
        break;
      }
      case 'b': addSlide(dirsDiag); break;
      case 'r': addSlide(dirsStraight); break;
      case 'q': addSlide(dirsAll); break;
      case 'k':{
        for(const [dr,dc] of dirsAll){
          const nr=r+dr, nc=c+dc;
          if(!this.inBounds(nr,nc)) continue;
          const target = this.board[nr][nc];
          if(!target) moves.push({fr:r,fc:c,tr:nr,tc:nc});
          else if(target.color!==piece.color) moves.push({fr:r,fc:c,tr:nr,tc:nc,capture:true});
        }
        const row = piece.color==='w' ? 7 : 0;
        if(r===row && c===4 && !this.isSquareAttacked(r,c,this.opponent(piece.color))){
          const kSide = piece.color==='w' ? this.castling.wK : this.castling.bK;
          const qSide = piece.color==='w' ? this.castling.wQ : this.castling.bQ;
          if(kSide && !this.board[row][5] && !this.board[row][6] &&
             this.board[row][7] && this.board[row][7].type==='r' && this.board[row][7].color===piece.color &&
             !this.isSquareAttacked(row,5,this.opponent(piece.color)) &&
             !this.isSquareAttacked(row,6,this.opponent(piece.color))){
            moves.push({fr:r,fc:c,tr:row,tc:6,castle:'king'});
          }
          if(qSide && !this.board[row][1] && !this.board[row][2] && !this.board[row][3] &&
             this.board[row][0] && this.board[row][0].type==='r' && this.board[row][0].color===piece.color &&
             !this.isSquareAttacked(row,3,this.opponent(piece.color)) &&
             !this.isSquareAttacked(row,2,this.opponent(piece.color))){
            moves.push({fr:r,fc:c,tr:row,tc:2,castle:'queen'});
          }
        }
        break;
      }
    }
    return moves;
  }

  /** Apakah square (r,c) diserang oleh warna attacker */
  isSquareAttacked(r,c,attackerColor){
    const pawnDir = attackerColor==='w' ? 1 : -1;
    for(const dc of [-1,1]){
      const pr=r+pawnDir, pc=c+dc;
      if(this.inBounds(pr,pc)){
        const p = this.board[pr][pc];
        if(p && p.type==='p' && p.color===attackerColor) return true;
      }
    }
    const jumps = [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]];
    for(const [dr,dc] of jumps){
      const nr=r+dr, nc=c+dc;
      if(this.inBounds(nr,nc)){
        const p = this.board[nr][nc];
        if(p && p.type==='n' && p.color===attackerColor) return true;
      }
    }
    for(let dr=-1;dr<=1;dr++) for(let dc=-1;dc<=1;dc++){
      if(dr===0&&dc===0) continue;
      const nr=r+dr, nc=c+dc;
      if(this.inBounds(nr,nc)){
        const p = this.board[nr][nc];
        if(p && p.type==='k' && p.color===attackerColor) return true;
      }
    }
    for(const [dr,dc] of [[-1,0],[1,0],[0,-1],[0,1]]){
      let nr=r+dr,nc=c+dc;
      while(this.inBounds(nr,nc)){
        const p = this.board[nr][nc];
        if(p){
          if(p.color===attackerColor && (p.type==='r'||p.type==='q')) return true;
          break;
        }
        nr+=dr; nc+=dc;
      }
    }
    for(const [dr,dc] of [[-1,-1],[-1,1],[1,-1],[1,1]]){
      let nr=r+dr,nc=c+dc;
      while(this.inBounds(nr,nc)){
        const p = this.board[nr][nc];
        if(p){
          if(p.color===attackerColor && (p.type==='b'||p.type==='q')) return true;
          break;
        }
        nr+=dr; nc+=dc;
      }
    }
    return false;
  }

  findKing(color){
    for(let r=0;r<8;r++) for(let c=0;c<8;c++){
      const p = this.board[r][c];
      if(p && p.type==='k' && p.color===color) return {r,c};
    }
    return null;
  }

  isInCheck(color){
    const k = this.findKing(color);
    if(!k) return false;
    return this.isSquareAttacked(k.r,k.c,this.opponent(color));
  }

  /** Semua langkah legal milik 'color' (memfilter pseudo-moves yang membuat raja sendiri check) */
  getLegalMoves(color){
    const all = [];
    for(let r=0;r<8;r++) for(let c=0;c<8;c++){
      const p = this.board[r][c];
      if(p && p.color===color){
        const pseudo = this._pseudoMoves(r,c);
        for(const m of pseudo){
          const clone = this.clone();
          clone._applyMoveRaw(m);
          if(!clone.isInCheck(color)) all.push(m);
        }
      }
    }
    return all;
  }

  getLegalMovesForSquare(r,c){
    const p = this.board[r][c];
    if(!p) return [];
    return this.getLegalMoves(p.color).filter(m=>m.fr===r&&m.fc===c);
  }

  /** Menerapkan move tanpa validasi legalitas (dipakai internal untuk simulasi) */
  _applyMoveRaw(move){
    const { fr,fc,tr,tc } = move;
    const piece = this.board[fr][fc];
    let captured = move.enPassantCapture ? this.board[fr][tc] : this.board[tr][tc];

    if(move.enPassantCapture){ this.board[fr][tc] = null; }

    this.board[tr][tc] = piece;
    this.board[fr][fc] = null;

    if(move.promotion){
      this.board[tr][tc] = { type: move.promoteTo || 'q', color: piece.color };
    }

    if(move.castle==='king'){
      this.board[tr][5] = this.board[tr][7];
      this.board[tr][7] = null;
    } else if(move.castle==='queen'){
      this.board[tr][3] = this.board[tr][0];
      this.board[tr][0] = null;
    }

    return captured;
  }

  /** Melakukan move resmi (update giliran, castling rights, en passant, riwayat, dsb) */
  makeMove(move){
    const piece = this.board[move.fr][move.fc];
    if(!piece) return null;
    const colorMoved = piece.color;

    const captured = this._applyMoveRaw(move);

    if(piece.type==='k'){
      if(colorMoved==='w'){ this.castling.wK=false; this.castling.wQ=false; }
      else { this.castling.bK=false; this.castling.bQ=false; }
    }
    if(piece.type==='r'){
      if(colorMoved==='w' && move.fr===7 && move.fc===0) this.castling.wQ=false;
      if(colorMoved==='w' && move.fr===7 && move.fc===7) this.castling.wK=false;
      if(colorMoved==='b' && move.fr===0 && move.fc===0) this.castling.bQ=false;
      if(colorMoved==='b' && move.fr===0 && move.fc===7) this.castling.bK=false;
    }
    if(captured && captured.type==='r'){
      if(move.tr===7 && move.tc===0) this.castling.wQ=false;
      if(move.tr===7 && move.tc===7) this.castling.wK=false;
      if(move.tr===0 && move.tc===0) this.castling.bQ=false;
      if(move.tr===0 && move.tc===7) this.castling.bK=false;
    }

    this.enPassant = move.doubleStep ? { row:(move.fr+move.tr)/2, col:move.fc } : null;

    if(piece.type==='p' || captured) this.halfmoveClock = 0; else this.halfmoveClock++;
    if(colorMoved==='b') this.fullmoveNumber++;

    if(captured){
      if(colorMoved==='w') this.capturedByWhite.push(captured.type);
      else this.capturedByBlack.push(captured.type);
    }

    this.turn = this.opponent(colorMoved);

    const record = {
      move, piece:{...piece}, captured: captured?{...captured}:null,
      san: this._toSAN(move, piece, captured, colorMoved),
      colorMoved
    };
    this.history.push(record);
    this._recordPosition();
    this._evaluateGameStatus();

    // Tambahkan tanda check/mate pada SAN setelah status dievaluasi
    if(this.gameOver && this.result==='checkmate') record.san += '#';
    else if(this.isInCheck(this.turn)) record.san += '+';

    return record;
  }

  _toSAN(move, piece, captured, color){
    if(move.castle==='king') return 'O-O';
    if(move.castle==='queen') return 'O-O-O';
    const file = FILES[move.tc];
    const rank = 8-move.tr;
    let s = '';
    const pieceLetter = { p:'', n:'N', b:'B', r:'R', q:'Q', k:'K' }[piece.type];
    s += pieceLetter;
    if(piece.type==='p' && (captured||move.enPassantCapture)) s += FILES[move.fc]+'x';
    else if(captured) s += 'x';
    s += file+rank;
    if(move.promotion) s += '='+(move.promoteTo||'q').toUpperCase();
    return s;
  }

  _posKey(){
    return this.board.map(row=>row.map(c=>c?c.color+c.type:'-').join('')).join('/') +
           '_' + this.turn + '_' + JSON.stringify(this.castling) + '_' + (this.enPassant?this.enPassant.row+','+this.enPassant.col:'-');
  }

  _recordPosition(){
    const key = this._posKey();
    this.positionCounts[key] = (this.positionCounts[key]||0)+1;
  }

  _evaluateGameStatus(){
    const legal = this.getLegalMoves(this.turn);
    const inCheck = this.isInCheck(this.turn);
    if(legal.length===0){
      this.gameOver = true;
      if(inCheck){ this.result='checkmate'; this.winner = this.opponent(this.turn); }
      else { this.result='stalemate'; this.winner=null; }
      return;
    }
    if(this.halfmoveClock>=100){ this.gameOver=true; this.result='draw50'; this.winner=null; return; }
    const key = this._posKey();
    if(this.positionCounts[key]>=3){ this.gameOver=true; this.result='repetition'; this.winner=null; return; }
    const pieces = [];
    for(let r=0;r<8;r++) for(let c=0;c<8;c++){ const p=this.board[r][c]; if(p) pieces.push(p); }
    if(pieces.length<=4){
      const nonKing = pieces.filter(p=>p.type!=='k');
      if(nonKing.length===0 || (nonKing.length===1 && (nonKing[0].type==='b'||nonKing[0].type==='n'))){
        this.gameOver = true; this.result='insufficient'; this.winner=null; return;
      }
    }
  }
}

/* ============================== AI ENGINE ============================== */
/**
 * ChessAI menggunakan algoritma Minimax dengan Alpha-Beta Pruning.
 * Tingkat kesulitan mengatur kedalaman pencarian (depth) dan sedikit randomness.
 */
class ChessAI {
  constructor(difficulty='medium'){
    this.setDifficulty(difficulty);
  }

  setDifficulty(difficulty){
    this.difficulty = difficulty;
    // Easy: depth dangkal + random noise tinggi -> AI sering blunder
    // Medium: depth sedang
    // Hard: depth lebih dalam, evaluasi lebih akurat
    this.depth = difficulty==='easy' ? 1 : (difficulty==='medium' ? 2 : 3);
    this.randomness = difficulty==='easy' ? 80 : (difficulty==='medium' ? 20 : 0);
  }

  /** Evaluasi posisi papan dari sudut pandang putih (positif = putih unggul) */
  evaluateBoard(engine){
    let score = 0;
    for(let r=0;r<8;r++){
      for(let c=0;c<8;c++){
        const p = engine.board[r][c];
        if(!p) continue;
        const idx = p.color==='w' ? (r*8+c) : ((7-r)*8+c);
        const val = PIECE_VALUE[p.type] + PST[p.type][idx];
        score += p.color==='w' ? val : -val;
      }
    }
    // bonus mobilitas kecil
    return score;
  }

  /** Minimax dengan alpha-beta pruning. Mengembalikan {score, move} */
  minimax(engine, depth, alpha, beta, maximizing){
    if(depth===0 || engine.gameOver){
      return { score: this.evaluateBoard(engine), move:null };
    }
    const color = maximizing ? 'w' : 'b';
    const moves = engine.getLegalMoves(color);
    if(moves.length===0){
      // checkmate/stalemate di node ini
      if(engine.isInCheck(color)) return { score: maximizing ? -999999+depth : 999999-depth, move:null };
      return { score:0, move:null };
    }
    // urutkan: capture dulu agar pruning lebih efektif
    moves.sort((a,b)=> (b.capture?1:0) - (a.capture?1:0));

    let bestMove = moves[0];
    if(maximizing){
      let maxEval = -Infinity;
      for(const m of moves){
        const child = engine.clone();
        child.makeMove({...m, promoteTo:'q'});
        const evalResult = this.minimax(child, depth-1, alpha, beta, false);
        if(evalResult.score > maxEval){ maxEval = evalResult.score; bestMove = m; }
        alpha = Math.max(alpha, evalResult.score);
        if(beta <= alpha) break;
      }
      return { score:maxEval, move:bestMove };
    } else {
      let minEval = Infinity;
      for(const m of moves){
        const child = engine.clone();
        child.makeMove({...m, promoteTo:'q'});
        const evalResult = this.minimax(child, depth-1, alpha, beta, true);
        if(evalResult.score < minEval){ minEval = evalResult.score; bestMove = m; }
        beta = Math.min(beta, evalResult.score);
        if(beta <= alpha) break;
      }
      return { score:minEval, move:bestMove };
    }
  }

  /** Memilih langkah terbaik untuk 'color' pada posisi engine saat ini */
  chooseMove(engine, color){
    const moves = engine.getLegalMoves(color);
    if(moves.length===0) return null;

    // Easy: dengan probabilitas tinggi pilih langkah acak (tetap legal)
    if(Math.random()*100 < this.randomness){
      return moves[Math.floor(Math.random()*moves.length)];
    }

    const maximizing = color==='w';
    const result = this.minimax(engine, this.depth, -Infinity, Infinity, maximizing);
    return result.move || moves[Math.floor(Math.random()*moves.length)];
  }
}

/* ============================== SOUND MANAGER ============================== */
/** Menghasilkan efek suara sederhana memakai Web Audio API (tanpa file eksternal) */
class SoundManager {
  constructor(){
    this.ctx = null;
    this.enabled = true;
    this.musicEnabled = false;
    this.musicNodes = null;
  }
  _ctx(){
    if(!this.ctx) this.ctx = new (window.AudioContext||window.webkitAudioContext)();
    return this.ctx;
  }
  _tone(freq, duration, type='sine', vol=0.18, delay=0){
    if(!this.enabled) return;
    try{
      const ctx = this._ctx();
      const osc = ctx.createOscillator();
      const gain = ctx.createGain();
      osc.type = type; osc.frequency.value = freq;
      gain.gain.value = vol;
      osc.connect(gain); gain.connect(ctx.destination);
      const t0 = ctx.currentTime + delay;
      gain.gain.setValueAtTime(vol, t0);
      gain.gain.exponentialRampToValueAtTime(0.001, t0+duration);
      osc.start(t0); osc.stop(t0+duration);
    }catch(e){ /* audio tidak tersedia */ }
  }
  move(){ this._tone(420,0.09,'triangle'); }
  capture(){ this._tone(280,0.12,'square'); this._tone(180,0.1,'square',0.14,0.05); }
  check(){ this._tone(660,0.15,'sawtooth'); this._tone(880,0.15,'sawtooth',0.15,0.08); }
  checkmate(){ this._tone(220,0.3,'sawtooth'); this._tone(160,0.4,'sawtooth',0.2,0.2); }
  promotion(){ this._tone(523,0.1); this._tone(659,0.1,'sine',0.18,0.1); this._tone(784,0.15,'sine',0.18,0.2); }
  victory(){ [523,659,784,1046].forEach((f,i)=>this._tone(f,0.25,'sine',0.16,i*0.13)); }
  click(){ this._tone(500,0.05,'triangle',0.1); }
  startMusic(){
    if(this.musicNodes) return;
    try{
      const ctx = this._ctx();
      const notes = [262,294,330,349,392,440,392,349];
      let i = 0;
      this.musicNodes = setInterval(()=>{
        if(!this.musicEnabled) return;
        this._tone(notes[i%notes.length], 0.5, 'sine', 0.04);
        i++;
      }, 600);
    }catch(e){}
  }
  stopMusic(){ if(this.musicNodes){ clearInterval(this.musicNodes); this.musicNodes=null; } }
}

/* ============================== GAME CONTROLLER (UI) ============================== */
class GameController {
  constructor(){
    this.engine = new ChessEngine();
    this.ai = new ChessAI('medium');
    this.sound = new SoundManager();

    this.mode = 'pvp';          // pvp | pvc | cvc
    this.difficulty = 'medium';
    this.humanColor = 'w';      // saat pvc, warna manusia
    this.boardFlipped = false;
    this.selected = null;       // {r,c}
    this.legalTargets = [];
    this.boardSnapshots = [];   // untuk Undo (deep copy)
    this.timers = { w:600, b:600 };
    this.timerInterval = null;
    this.pendingPromotion = null;
    this.settings = this.loadSettings();
    this.stats = this.loadStats();
    this.sessionStart = null;

    this.applySettings();
    this.bindEvents();
    this.renderStatsScreen();
  }

  /* ---------- LOCAL STORAGE ---------- */
  loadSettings(){
    const def = { theme:'dark', boardColor:'classic', pieceStyle:'unicode-filled', sound:true, music:false, coords:true };
    try{
      const raw = localStorage.getItem('chess_settings');
      return raw ? {...def, ...JSON.parse(raw)} : def;
    }catch(e){ return def; }
  }
  saveSettings(){ localStorage.setItem('chess_settings', JSON.stringify(this.settings)); }

  loadStats(){
    const def = { total:0, win:0, lose:0, draw:0, playtimeMinutes:0 };
    try{
      const raw = localStorage.getItem('chess_stats');
      return raw ? {...def, ...JSON.parse(raw)} : def;
    }catch(e){ return def; }
  }
  saveStats(){ localStorage.setItem('chess_stats', JSON.stringify(this.stats)); }

  applySettings(){
    document.documentElement.setAttribute('data-theme', this.settings.theme);
    document.documentElement.setAttribute('data-board', this.settings.boardColor);
    this.sound.enabled = this.settings.sound;
    this.sound.musicEnabled = this.settings.music;

    // sinkronkan kontrol UI
    document.querySelectorAll('[data-theme]').forEach(b=>b.classList.toggle('active', b.dataset.theme===this.settings.theme));
    document.getElementById('board-color-select').value = this.settings.boardColor;
    document.getElementById('piece-style-select').value = this.settings.pieceStyle;
    document.getElementById('toggle-sound').checked = this.settings.sound;
    document.getElementById('toggle-music').checked = this.settings.music;
    document.getElementById('toggle-coords').checked = this.settings.coords;
    document.getElementById('btn-sound-toggle').textContent = this.settings.sound ? '🔊' : '🔇';

    if(this.settings.music) this.sound.startMusic(); else this.sound.stopMusic();
  }

  /* ---------- NAVIGASI LAYAR ---------- */
  showScreen(id){
    document.querySelectorAll('.screen').forEach(s=>s.classList.remove('active'));
    document.getElementById(id).classList.add('active');
  }

  toast(msg, ms=2200){
    const t = document.getElementById('toast');
    t.textContent = msg;
    t.classList.remove('hidden');
    clearTimeout(this._toastTimer);
    this._toastTimer = setTimeout(()=>t.classList.add('hidden'), ms);
  }

  /* ---------- EVENT BINDING ---------- */
  bindEvents(){
    document.getElementById('btn-play').onclick = ()=>{ this.sound.click(); this.showScreen('screen-mode'); };
    document.getElementById('btn-settings').onclick = ()=>{ this.sound.click(); this.showScreen('screen-settings'); };
    document.getElementById('btn-stats').onclick = ()=>{ this.sound.click(); this.renderStatsScreen(); this.showScreen('screen-stats'); };
    document.getElementById('btn-about').onclick = ()=>{ this.sound.click(); this.showScreen('screen-about'); };
    document.getElementById('btn-back-home-1').onclick = ()=>this.showScreen('screen-home');
    document.getElementById('btn-back-home-2').onclick = ()=>this.showScreen('screen-home');
    document.getElementById('btn-back-home-3').onclick = ()=>this.showScreen('screen-home');
    document.getElementById('btn-back-home-4').onclick = ()=>this.showScreen('screen-home');

    document.querySelectorAll('.mode-card').forEach(card=>{
      card.onclick = ()=>{
        this.sound.click();
        document.querySelectorAll('.mode-card').forEach(c=>c.classList.remove('selected'));
        card.classList.add('selected');
        this.mode = card.dataset.mode;
        const diffBox = document.getElementById('difficulty-select');
        diffBox.classList.remove('hidden');
      };
    });
    document.querySelectorAll('.btn-diff').forEach(btn=>{
      btn.onclick = ()=>{
        document.querySelectorAll('.btn-diff').forEach(b=>b.classList.remove('active'));
        btn.classList.add('active');
        this.difficulty = btn.dataset.diff;
      };
    });
    document.getElementById('btn-start-game').onclick = ()=>this.startGame();

    // Settings
    document.querySelectorAll('[data-theme]').forEach(btn=>{
      btn.onclick = ()=>{
        this.settings.theme = btn.dataset.theme;
        this.saveSettings(); this.applySettings();
      };
    });
    document.getElementById('board-color-select').onchange = (e)=>{
      this.settings.boardColor = e.target.value; this.saveSettings(); this.applySettings();
    };
    document.getElementById('piece-style-select').onchange = (e)=>{
      this.settings.pieceStyle = e.target.value; this.saveSettings(); this.renderBoard();
    };
    document.getElementById('toggle-sound').onchange = (e)=>{
      this.settings.sound = e.target.checked; this.saveSettings(); this.applySettings();
    };
    document.getElementById('toggle-music').onchange = (e)=>{
      this.settings.music = e.target.checked; this.saveSettings(); this.applySettings();
    };
    document.getElementById('toggle-coords').onchange = (e)=>{
      this.settings.coords = e.target.checked; this.saveSettings(); this.renderBoard();
    };

    document.getElementById('btn-reset-stats').onclick = ()=>{
      if(confirm('Reset semua statistik?')){
        this.stats = { total:0, win:0, lose:0, draw:0, playtimeMinutes:0 };
        this.saveStats(); this.renderStatsScreen();
      }
    };

    // Game controls
    document.getElementById('btn-exit-game').onclick = ()=>{ this.stopTimer(); this.showScreen('screen-home'); };
    document.getElementById('btn-flip-board').onclick = ()=>{ this.boardFlipped=!this.boardFlipped; this.renderBoard(); this.sound.click(); };
    document.getElementById('btn-fullscreen').onclick = ()=>{
      if(!document.fullscreenElement) document.documentElement.requestFullscreen().catch(()=>{});
      else document.exitFullscreen();
    };
    document.getElementById('btn-sound-toggle').onclick = ()=>{
      this.settings.sound = !this.settings.sound; this.saveSettings(); this.applySettings();
    };
    document.getElementById('btn-undo').onclick = ()=>this.undoMove();
    document.getElementById('btn-restart').onclick = ()=>{ if(confirm('Mulai ulang permainan?')) this.startGame(); };
    document.getElementById('btn-resign').onclick = ()=>this.resign();
    document.getElementById('btn-offer-draw').onclick = ()=>this.offerDraw();
    document.getElementById('btn-export-pgn').onclick = ()=>this.exportPGN();
    document.getElementById('btn-import-pgn').onclick = ()=>document.getElementById('modal-import').classList.remove('hidden');
    document.getElementById('btn-cancel-import').onclick = ()=>document.getElementById('modal-import').classList.add('hidden');
    document.getElementById('btn-confirm-import').onclick = ()=>this.importPGN();

    document.getElementById('btn-gameover-restart').onclick = ()=>{ document.getElementById('modal-gameover').classList.add('hidden'); this.startGame(); };
    document.getElementById('btn-gameover-home').onclick = ()=>{ document.getElementById('modal-gameover').classList.add('hidden'); this.stopTimer(); this.showScreen('screen-home'); };
  }

  /* ---------- MULAI PERMAINAN ---------- */
  startGame(){
    this.engine.reset();
    this.ai.setDifficulty(this.difficulty);
    this.boardSnapshots = [];
    this.selected = null;
    this.legalTargets = [];
    this.timers = { w:600, b:600 };
    this.boardFlipped = (this.mode==='pvc' && this.humanColor==='b');
    this.sessionStart = Date.now();

    document.getElementById('black-name').textContent = this.mode==='pvp' ? 'Hitam' : (this.mode==='cvc'?'Computer (Hitam)':'Computer');
    document.getElementById('white-name').textContent = this.mode==='cvc' ? 'Computer (Putih)' : 'Putih';

    this.showScreen('screen-game');
    this.renderBoard();
    this.updateSidePanel();
    this.startTimer();

    if(this.mode==='cvc') setTimeout(()=>this.maybeAIMove(), 600);
  }

  /* ---------- TIMER ---------- */
  startTimer(){
    this.stopTimer();
    this.timerInterval = setInterval(()=>{
      if(this.engine.gameOver) return;
      this.timers[this.engine.turn] -= 1;
      if(this.timers[this.engine.turn] <= 0){
        this.timers[this.engine.turn] = 0;
        this.endGame(this.engine.opponent(this.engine.turn), 'timeout');
      }
      this.updateTimersUI();
    }, 1000);
  }
  stopTimer(){ if(this.timerInterval){ clearInterval(this.timerInterval); this.timerInterval=null; } }
  updateTimersUI(){
    const fmt = s => `${String(Math.floor(s/60)).padStart(2,'0')}:${String(s%60).padStart(2,'0')}`;
    const wEl = document.getElementById('white-timer'), bEl = document.getElementById('black-timer');
    wEl.textContent = fmt(this.timers.w);
    bEl.textContent = fmt(this.timers.b);
    wEl.classList.toggle('active-timer', this.engine.turn==='w' && !this.engine.gameOver);
    bEl.classList.toggle('active-timer', this.engine.turn==='b' && !this.engine.gameOver);
    wEl.classList.toggle('low-time', this.timers.w<=30);
    bEl.classList.toggle('low-time', this.timers.b<=30);
  }

  /* ---------- RENDER BOARD ---------- */
  renderBoard(){
    const boardEl = document.getElementById('chess-board');
    boardEl.innerHTML = '';
    const lastRecord = this.engine.history[this.engine.history.length-1];
    const kingInCheck = this.engine.isInCheck(this.engine.turn) ? this.engine.findKing(this.engine.turn) : null;

    for(let displayRow=0; displayRow<8; displayRow++){
      for(let displayCol=0; displayCol<8; displayCol++){
        const r = this.boardFlipped ? 7-displayRow : displayRow;
        const c = this.boardFlipped ? 7-displayCol : displayCol;

        const sq = document.createElement('div');
        sq.className = 'square ' + (((r+c)%2===0) ? 'light':'dark');
        sq.dataset.r = r; sq.dataset.c = c;

        if(this.selected && this.selected.r===r && this.selected.c===c) sq.classList.add('selected');
        if(lastRecord && ((lastRecord.move.fr===r&&lastRecord.move.fc===c)||(lastRecord.move.tr===r&&lastRecord.move.tc===c))) sq.classList.add('last-move');
        if(kingInCheck && kingInCheck.r===r && kingInCheck.c===c) sq.classList.add('in-check');

        // koordinat
        if(this.settings.coords){
          if(displayCol===0){
            const rl = document.createElement('span');
            rl.className='coord-label'; rl.textContent = 8-r;
            sq.appendChild(rl);
          }
          if(displayRow===7){
            const fl = document.createElement('span');
            fl.className='coord-label file-label'; fl.textContent = FILES[c];
            sq.appendChild(fl);
          }
        }

        const piece = this.engine.board[r][c];
        if(piece){
          const pEl = document.createElement('span');
          pEl.className = 'piece ' + (piece.color==='w'?'white-piece':'black-piece');
          pEl.textContent = PIECE_UNICODE[piece.color][piece.type];
          sq.appendChild(pEl);
        }

        const hint = this.legalTargets.find(m=>m.tr===r && m.tc===c);
        if(hint){
          const h = document.createElement('span');
          h.className = (piece) ? 'capture-hint' : 'move-hint';
          sq.appendChild(h);
        }

        sq.addEventListener('click', ()=>this.onSquareClick(r,c));
        boardEl.appendChild(sq);
      }
    }
    this.updateTimersUI();
  }

  /* ---------- INTERAKSI PAPAN ---------- */
  isHumanTurn(){
    if(this.engine.gameOver) return false;
    if(this.mode==='pvp') return true;
    if(this.mode==='cvc') return false;
    return this.engine.turn === this.humanColor;
  }

  onSquareClick(r,c){
    if(!this.isHumanTurn()) return;
    const piece = this.engine.board[r][c];

    if(this.selected){
      const move = this.legalTargets.find(m=>m.tr===r && m.tc===c);
      if(move){
        this.executeMove(move);
        this.selected = null; this.legalTargets = [];
        this.renderBoard();
        return;
      }
      // klik bidak sendiri lain -> ganti seleksi
      if(piece && piece.color===this.engine.turn){
        this.selected = {r,c};
        this.legalTargets = this.engine.getLegalMovesForSquare(r,c);
      } else {
        this.selected = null; this.legalTargets = [];
      }
      this.renderBoard();
      return;
    }

    if(piece && piece.color===this.engine.turn){
      this.selected = {r,c};
      this.legalTargets = this.engine.getLegalMovesForSquare(r,c);
      this.renderBoard();
    }
  }

  /* ---------- EKSEKUSI MOVE ---------- */
  executeMove(move){
    if(move.promotion && !move.promoteTo){
      this.pendingPromotion = move;
      this.showPromotionModal(move);
      return;
    }
    // simpan snapshot sebelum move untuk undo
    this.boardSnapshots.push(this.engine.clone());

    const wasCapture = !!(this.engine.board[move.tr][move.tc] || move.enPassantCapture);
    const record = this.engine.makeMove(move);

    if(this.settings.sound){
      if(move.promotion) this.sound.promotion();
      else if(wasCapture) this.sound.capture();
      else this.sound.move();
    }

    this.afterMove(record, wasCapture);
  }

  showPromotionModal(move){
    const modal = document.getElementById('modal-promotion');
    const opts = document.getElementById('promotion-options');
    opts.innerHTML = '';
    const color = this.engine.board[move.fr][move.fc].color;
    ['q','r','b','n'].forEach(type=>{
      const btn = document.createElement('button');
      btn.textContent = PIECE_UNICODE[color][type];
      btn.onclick = ()=>{
        modal.classList.add('hidden');
        const finalMove = {...this.pendingPromotion, promoteTo:type};
        this.pendingPromotion = null;
        this.executeMove(finalMove);
        this.selected = null; this.legalTargets = [];
        this.renderBoard();
      };
      opts.appendChild(btn);
    });
    modal.classList.remove('hidden');
  }

  afterMove(record, wasCapture){
    this.updateSidePanel();
    this.renderBoard();

    if(this.engine.gameOver){
      this.handleGameOver();
      return;
    }
    if(this.engine.isInCheck(this.engine.turn) && this.settings.sound) this.sound.check();

    // giliran AI?
    setTimeout(()=>this.maybeAIMove(), 400);
  }

  maybeAIMove(){
    if(this.engine.gameOver) return;
    const turnColor = this.engine.turn;
    const aiShouldMove =
      (this.mode==='pvc' && turnColor !== this.humanColor) ||
      (this.mode==='cvc');
    if(!aiShouldMove) return;

    this.toast('Computer sedang berpikir...', 900);
    setTimeout(()=>{
      const move = this.ai.chooseMove(this.engine, turnColor);
      if(!move) return;
      if(move.promotion) move.promoteTo = 'q';
      this.boardSnapshots.push(this.engine.clone());
      const wasCapture = !!(this.engine.board[move.tr][move.tc] || move.enPassantCapture);
      const record = this.engine.makeMove(move);
      if(this.settings.sound){
        if(move.promotion) this.sound.promotion();
        else if(wasCapture) this.sound.capture();
        else this.sound.move();
      }
      this.afterMove(record, wasCapture);
    }, 350);
  }

  /* ---------- UNDO / RESTART / RESIGN / DRAW ---------- */
  undoMove(){
    if(this.boardSnapshots.length===0){ this.toast('Tidak ada langkah untuk di-undo'); return; }
    // jika lawan AI, undo 2 langkah agar kembali ke giliran manusia
    let steps = 1;
    if(this.mode==='pvc' && this.boardSnapshots.length>=2) steps = 2;
    for(let i=0;i<steps;i++){
      const snap = this.boardSnapshots.pop();
      if(snap) this.engine = snap;
    }
    this.selected = null; this.legalTargets = [];
    this.renderBoard();
    this.updateSidePanel();
    this.sound.click();
  }

  resign(){
    if(this.engine.gameOver) return;
    if(!confirm('Yakin ingin resign?')) return;
    const winner = this.mode==='pvp' ? this.engine.opponent(this.engine.turn) : this.engine.opponent(this.humanColor)===this.engine.turn ? this.humanColor : this.engine.opponent(this.engine.turn);
    this.endGame(this.engine.opponent(this.engine.turn), 'resign');
  }

  offerDraw(){
    if(this.engine.gameOver) return;
    if(confirm('Tawarkan seri (draw)? Lawan dianggap menerima.')){
      this.endGame(null, 'draw-agreed');
    }
  }

  endGame(winnerColor, reason){
    this.engine.gameOver = true;
    this.engine.result = reason;
    this.engine.winner = winnerColor;
    this.handleGameOver();
  }

  handleGameOver(){
    this.stopTimer();
    this.updateSidePanel();
    const { result, winner } = this.engine;
    let title = 'Permainan Selesai', msg = '';

    const winnerLabel = winner==='w' ? 'Putih' : (winner==='b' ? 'Hitam' : null);

    switch(result){
      case 'checkmate': title='Skakmat! ♛'; msg = `${winnerLabel} menang dengan Checkmate.`; break;
      case 'stalemate': title='Seri (Stalemate)'; msg='Tidak ada langkah legal, permainan seri.'; break;
      case 'draw50': title='Seri (50-Move Rule)'; msg='50 langkah tanpa capture/pion bergerak.'; break;
      case 'repetition': title='Seri (Repetisi)'; msg='Posisi yang sama terjadi 3 kali.'; break;
      case 'insufficient': title='Seri'; msg='Materi tidak cukup untuk skakmat.'; break;
      case 'resign': title='Resign'; msg=`${winnerLabel} menang karena lawan resign.`; break;
      case 'draw-agreed': title='Seri Disepakati'; msg='Kedua pemain setuju untuk seri.'; break;
      case 'timeout': title='Waktu Habis'; msg=`${winnerLabel} menang karena waktu lawan habis.`; break;
      default: msg='Permainan berakhir.';
    }

    document.getElementById('gameover-title').textContent = title;
    document.getElementById('gameover-message').textContent = msg;
    document.getElementById('modal-gameover').classList.remove('hidden');

    if(this.settings.sound){
      if(result==='checkmate') this.sound.checkmate();
      if(winner) this.sound.victory();
    }
    if(winner) document.querySelector('.board-container').classList.add('win-flash');

    this.recordStats(winner, result);
  }

  recordStats(winner, reason){
    this.stats.total++;
    const playMinutes = this.sessionStart ? Math.round((Date.now()-this.sessionStart)/60000) : 0;
    this.stats.playtimeMinutes += playMinutes;

    if(this.mode==='pvc'){
      if(winner===null) this.stats.draw++;
      else if(winner===this.humanColor) this.stats.win++;
      else this.stats.lose++;
    } else {
      // pvp/cvc: hitung sebagai draw/win generik (tidak ada "human" pasti menang/kalah di cvc)
      if(winner===null) this.stats.draw++;
      else this.stats.win++;
    }
    this.saveStats();
    this.renderStatsScreen();
  }

  renderStatsScreen(){
    const s = this.stats;
    document.getElementById('stat-total').textContent = s.total;
    document.getElementById('stat-win').textContent = s.win;
    document.getElementById('stat-lose').textContent = s.lose;
    document.getElementById('stat-draw').textContent = s.draw;
    const wr = s.total>0 ? Math.round((s.win/s.total)*100) : 0;
    document.getElementById('stat-winrate').textContent = wr+'%';
    document.getElementById('stat-playtime').textContent = s.playtimeMinutes+'m';
  }

  /* ---------- SIDE PANEL ---------- */
  updateSidePanel(){
    const turnText = this.engine.gameOver ? 'Permainan Selesai' : ('Giliran: ' + (this.engine.turn==='w'?'Putih':'Hitam'));
    document.getElementById('turn-indicator').textContent = turnText;

    let status = '';
    if(!this.engine.gameOver && this.engine.isInCheck(this.engine.turn)) status = '⚠ Raja sedang Check!';
    document.getElementById('game-status').textContent = status;

    // move history
    const histEl = document.getElementById('move-history');
    histEl.innerHTML = '';
    const hist = this.engine.history;
    for(let i=0;i<hist.length;i+=2){
      const num = document.createElement('div'); num.className='mv-num'; num.textContent = (i/2+1)+'.';
      const w = document.createElement('div'); w.className='mv-white'; w.textContent = hist[i] ? hist[i].san : '';
      const b = document.createElement('div'); b.className='mv-black'; b.textContent = hist[i+1] ? hist[i+1].san : '';
      if(i===hist.length-1) w.classList.add('current');
      if(i+1===hist.length-1) b.classList.add('current');
      histEl.appendChild(num); histEl.appendChild(w); histEl.appendChild(b);
    }
    histEl.scrollTop = histEl.scrollHeight;

    // captured pieces
    const renderCaptured = (arr) => arr.map(t=>PIECE_UNICODE.b[t]||'').join('');
    document.getElementById('captured-by-white').textContent = this.engine.capturedByWhite.map(t=>PIECE_UNICODE['b'][t]).join(' ');
    document.getElementById('captured-by-black').textContent = this.engine.capturedByBlack.map(t=>PIECE_UNICODE['w'][t]).join(' ');
  }

  /* ---------- PGN EXPORT / IMPORT (sederhana, berbasis SAN yang sudah dihasilkan) ---------- */
  exportPGN(){
    const hist = this.engine.history;
    if(hist.length===0){ this.toast('Belum ada langkah untuk di-export'); return; }
    let pgn = '';
    for(let i=0;i<hist.length;i+=2){
      pgn += (i/2+1)+'. '+hist[i].san+' ';
      if(hist[i+1]) pgn += hist[i+1].san+' ';
    }
    const resultTag = this.engine.gameOver
      ? (this.engine.winner==='w' ? '1-0' : this.engine.winner==='b' ? '0-1' : '1/2-1/2')
      : '*';
    pgn += resultTag;

    const blob = new Blob([pgn], {type:'text/plain'});
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url; a.download = 'game.pgn'; a.click();
    URL.revokeObjectURL(url);
    this.toast('PGN berhasil di-export');
  }

  importPGN(){
    const text = document.getElementById('import-pgn-text').value.trim();
    if(!text){ this.toast('Teks PGN kosong'); return; }
    // parsing sederhana: hapus nomor langkah & hasil, lalu coba cocokkan SAN dengan legal moves
    const tokens = text.replace(/\d+\.(\.\.)?/g,' ').replace(/(1-0|0-1|1\/2-1\/2|\*)/g,' ').split(/\s+/).filter(Boolean);
    this.engine.reset();
    this.boardSnapshots = [];
    let ok = true;
    for(const san of tokens){
      const cleanSan = san.replace('+','').replace('#','');
      const color = this.engine.turn;
      const moves = this.engine.getLegalMoves(color);
      const match = moves.find(m=>{
        const tmp = this.engine.clone();
        const rec = tmp.makeMove({...m, promoteTo:'q'});
        return rec.san.replace('+','').replace('#','') === cleanSan;
      });
      if(!match){ ok = false; break; }
      this.boardSnapshots.push(this.engine.clone());
      this.engine.makeMove({...match, promoteTo:'q'});
    }
    document.getElementById('modal-import').classList.add('hidden');
    this.renderBoard();
    this.updateSidePanel();
    if(this.engine.gameOver) this.handleGameOver();
    this.toast(ok ? 'PGN berhasil di-import' : 'Sebagian PGN tidak valid / tidak dikenali');
  }
}

/* ============================== INISIALISASI ============================== */
document.addEventListener('DOMContentLoaded', ()=>{
  window.gameController = new GameController();
});
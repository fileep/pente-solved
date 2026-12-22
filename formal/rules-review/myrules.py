"""My own Pente rules, written ONLY from pente.org help, the 1987 proposal and paper Section 2.
Points are strings like 'K10' (column letters skip I), row 1 at the bottom."""
COLS = "ABCDEFGHJKLMNOPQRST"
assert len(COLS) == 19
W, B = "W", "B"
def other(c): return B if c == W else W
def name(c, r): return COLS[c] + str(r + 1)          # c, r in 0..18
def inside(c, r): return 0 <= c <= 18 and 0 <= r <= 18
EIGHT = [(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]
FOUR = [(1,0),(0,1),(1,1),(1,-1)]

class Game:
    def __init__(self, stones=None, turn=W, pairs=None, over=None):
        self.s = dict(stones or {})      # (col,row) -> colour, empty points absent
        self.turn = turn
        self.pairs = dict(pairs or {W: 0, B: 0})
        self.over = over                 # None, 'W', 'B', 'D'
        self.passes = 0
    def legal(self, p):
        return self.over is None and inside(*p) and p not in self.s
    def place(self, p):
        """Returns info dict. Raises on an illegal move."""
        if not self.legal(p): raise ValueError("illegal")
        me, opp = self.turn, other(self.turn)
        c, r = p
        self.s[p] = me
        taken = []
        ndirs = []
        for (dc, dr) in EIGHT:
            a, b, e = (c+dc, r+dr), (c+2*dc, r+2*dr), (c+3*dc, r+3*dr)
            if inside(*e) and self.s.get(a) == opp and self.s.get(b) == opp and self.s.get(e) == me:
                taken += [a, b]; ndirs.append((dc, dr))
        for q in taken:
            del self.s[q]
        self.pairs[me] += len(ndirs)
        best = 0
        rowdirs = []
        for (dc, dr) in FOUR:
            n = 1
            for sg in (1, -1):
                k = 1
                while self.s.get((c+sg*k*dc, r+sg*k*dr)) == me:
                    n += 1; k += 1
            if n >= 5: rowdirs.append((dc, dr))
            best = max(best, n)
        five = best >= 5
        capwin = self.pairs[me] >= 5
        if five or capwin: self.over = me
        elif len(self.s) == 361: self.over = "D"
        self.turn = opp
        self.passes = 0
        return dict(taken=taken, dirs=ndirs, run=best, rowdirs=rowdirs, five=five, capwin=capwin)
    def pass_(self):
        """1987 proposal: a move may be a pass; two in a row = draw."""
        if self.over is not None: raise ValueError("illegal")
        self.passes += 1
        self.turn = other(self.turn)
        if self.passes == 2: self.over = "D"
    def key(self):
        return ("".join({W:"W",B:"B",None:"."}[self.s.get((c, r))] for c in range(19) for r in range(19)),
                self.turn, self.pairs[W], self.pairs[B], self.over or "-")

"""Makes test commands and, from my own rules (myrules.py), the expected answers and counts of each kind."""
import random, sys
from collections import Counter
import myrules as m
from myrules import W, B, EIGHT, FOUR, Game, other, inside
rnd = random.Random(20261219)
cmds = open('t/cmds.txt','w',newline='\n'); exp = open('t/exp.txt','w',newline='\n')
cnt = Counter()
NEXP = 0
def ex(s):
    global NEXP
    exp.write(s+'\n'); NEXP += 1
def st(g):
    k = g.key(); return f"{k[0]} {k[1]} {k[2]} {k[3]}"
def setpos(g): cmds.write("S "+st(g)+"\n")
def query(g, kind):
    """legality and winning flag of all 361 points and the 80 points just outside the board"""
    cmds.write("Q\n"); out=[]
    empty = len(g.s)==0
    for c in range(-1,20):
        for r in range(-1,20):
            p=(c,r)
            if not inside(c,r): out.append('-'); cnt['Q: off-board point refused']+=1; continue
            if p in g.s: out.append('-'); cnt['Q: occupied point refused']+=1; continue
            if empty and p!=(9,9): out.append('-'); cnt['Q: first stone off the center refused']+=1; continue
            h=Game(g.s,g.turn,g.pairs); i=h.place(p)
            out.append('w' if h.over==g.turn else 'o')
            cnt['Q: winning flag compared']+=1
            if h.over==g.turn: cnt['Q: winning moves seen']+=1
    ex(''.join(out)); cnt['positions with all 441 points compared']+=1
taken_points=None
def move(g,p,kind):
    """one compared move; counts what happened"""
    me=g.turn; before=dict(g.s); pb=dict(g.pairs)
    cmds.write(f"M {p[0]} {p[1]}\n")
    i=g.place(p)
    ex(("11" if g.over==me else "10")+" "+st(g))
    cnt['MOVES compared']+=1; cnt['moves: '+kind]+=1
    cnt['mover '+me]+=1
    n=len(i['dirs'])
    if n: cnt['captures: %d pair(s) in one move'%n]+=1
    for d in i['dirs']: cnt['capture direction %s'%(d,)]+=1
    if n:
        if any(q[0] in(0,18) or q[1] in(0,18) for q in i['taken']+[p]+[(p[0]+3*d[0],p[1]+3*d[1]) for d in i['dirs']]): cnt['capture touching an edge']+=1
        if any(p[0] in(0,18) and p[1] in(0,18) or (p[0]+3*d[0] in(0,18) and p[1]+3*d[1] in(0,18)) for d in i['dirs']): cnt['capture with a corner stone']+=1
    # near misses, looked up in the position before the move
    opp=other(me)
    for d in EIGHT:
        q=[(p[0]+k*d[0],p[1]+k*d[1]) for k in range(1,6)]
        v=[before.get(x) if inside(*x) else '#' for x in q]
        if v[0]==opp and v[1]==me: cnt['near miss: one stone bracketed']+=1
        if v[0]==v[1]==v[2]==opp and v[3]==me: cnt['near miss: three stones bracketed']+=1
        if v[0]==v[1]==v[2]==v[3]==opp and v[4]==me: cnt['near miss: four stones bracketed']+=1
        if v[0]==v[1]==opp and v[2] is None: cnt['near miss: pair open behind']+=1
        if v[0]==v[1]==opp and v[2]=='#': cnt['near miss: pair against the edge']+=1
        # moving into a bracket: own stone next to p, enemy on both ends
        z=(p[0]-d[0],p[1]-d[1])
        if v[0]==me and v[1]==opp and inside(*z) and before.get(z)==opp: cnt['safe move between two enemies']+=1
        if v[0]==me and v[1]==me and v[2]==opp and inside(*z) and before.get(z)==opp: cnt['safe move making three between two enemies']+=1
    if i['five']:
        cnt['row: longest run %s'%('9+' if i['run']>=9 else i['run'])]+=1
        for d in i['rowdirs']: cnt['row direction %s'%(d,)]+=1
        if len(i['rowdirs'])>1: cnt['two or more rows at once']+=1
        if n==1: cnt['row and one capture together']+=1
        if n>=2: cnt['row and 2+ captures together']+=1
        if i['capwin']: cnt['row and fifth pair together']+=1
        # could the row be broken by a capture of the opponent at once?
        if breakable(g,p,me,i): cnt['five that a capture could break']+=1
    elif i['run']==4: cnt['four made, no win']+=1
    if i['capwin'] and not i['five']: cnt['win by pairs only, total %d'%min(g.pairs[me],9)]+=1
    if n and g.pairs[me]==4: cnt['fourth pair, no win by pairs']+=1
    if n and pb[me]<5 and g.pairs[me]>5: cnt['more than five pairs reached']+=1
    if g.over=='D': cnt['full board after the move']+=1
    return i
def breakable(g,p,me,i):
    opp=other(me)
    for d in i['rowdirs']:
        for sg in(1,-1):
            k=0
            while g.s.get((p[0]+sg*k*d[0],p[1]+sg*k*d[1]))==me:
                x=(p[0]+sg*k*d[0],p[1]+sg*k*d[1]); k+=1
                for e in EIGHT:
                    if (e==d or (-e[0],-e[1])==d): continue
                    for s in (0,1):   # x is first or second stone of the pair in direction e
                        a=[(x[0]+(t-1-s)*e[0],x[1]+(t-1-s)*e[1]) for t in range(4)]
                        if all(inside(*y) for y in a):
                            v=[g.s.get(y) for y in a]
                            if v[1]==v[2]==me and {v[0],v[3]}=={None,opp}: return True
    return False

def playgame(style,kind,q=0.03):
    g=Game(); cmds.write("G\n"); ex(st(g)); gone=set(); n=0
    if rnd.random()<0.1: query(g,kind)
    while g.over is None:
        free=[p for p in ((c,r) for c in range(19) for r in range(19)) if p not in g.s] if n else [(9,9)]
        if n and g.turn==B and rnd.random()<0.02 and g.passes==0:
            g.pass_(); cmds.write("X\n"); ex(st(g)); cnt['passes compared']+=1; continue
        if style=='uniform' or n==0: p=rnd.choice(free)
        else:
            near=[p for p in free if any((p[0]+a,p[1]+b) in g.s for a in(-2,-1,0,1,2) for b in(-2,-1,0,1,2))] or free
            if style=='near': p=rnd.choice(near)
            else:   # sample some moves; avoid wins so that games last, like captures (or refuse them)
                best=None
                for p0 in rnd.sample(near,min(12,len(near))):
                    h=Game(g.s,g.turn,g.pairs); i=h.place(p0)
                    v=rnd.random()+ (len(i['dirs'])*(2 if style=='cap' else -2)) - (50 if h.over in(W,B) else 0) - (3*(i['run']>=4) if style!='cap' else 0)
                    if best is None or v>best[0]: best=(v,p0)
                p=best[1]
        if p in gone: cnt['stone played on a captured point']+=1
        i=move(g,p,kind); gone|=set(i['taken']); gone.discard(p); n+=1
        if rnd.random()<q: query(g,kind)
    cnt['games: '+kind]+=1
    cnt['game ended: '+{'W':'White won','B':'Black won','D':'full board'}[g.over]]+=1
    if g.over=='D': query(g,kind)

def noise(s,keep,dens):
    for c in range(19):
        for r in range(19):
            if (c,r) not in s and (c,r) not in keep and rnd.random()<dens: s[(c,r)]=rnd.choice((W,B))
def one(s,turn,p,pairs,kind,q=0.1):
    g=Game(s,turn,pairs); setpos(g); 
    if rnd.random()<q: query(g,kind)
    move(g,p,kind)
def anypairs(): return {W:rnd.randint(0,4),B:rnd.randint(0,4)}

def subsets(reps):
    """every subset of the 8 directions as captures; other directions get near misses"""
    for _ in range(reps):
        for sub in range(256):
            c,r=rnd.randint(0,18),rnd.randint(0,18)
            if rnd.random()<0.5: c,r=rnd.randint(3,15),rnd.randint(3,15)
            me=rnd.choice((W,B)); op=other(me); s={}
            for k,d in enumerate(EIGHT):
                pat=[op,op,me] if sub>>k&1 else rnd.choice(([op,me],[op,op,op,me],[op,op,None],[me,op,op,me],[op,None,op,me],[op,op,op,op,me],[me,op],[me,me,op],[]))
                for j,v in enumerate(pat):
                    x=(c+(j+1)*d[0],r+(j+1)*d[1])
                    if inside(*x) and v: s[x]=v
            keep={(c+j*d[0],r+j*d[1]) for d in EIGHT for j in range(0,6)}
            noise(s,keep,rnd.choice((0,0,.1,.4)))
            one(s,me,(c,r),anypairs(),'constructed: direction subsets')
def rows(reps):
    """rows of length 3..9 with the new stone anywhere, all directions, edges, with captures from the same move"""
    for _ in range(reps):
        for d in FOUR:
            for L in range(3,10):
                for k in range(L):
                    for t in range(200):
                        c,r=rnd.randint(0,18),rnd.randint(0,18)
                        pts=[(c+(j-k)*d[0],r+(j-k)*d[1]) for j in range(L)]
                        if all(inside(*x) for x in pts): break
                    else: continue
                    me=rnd.choice((W,B)); op=other(me); s={x:me for x in pts if x!=(c,r)}
                    if rnd.random()<0.2 and L>4:    # a hole: no win unless the rest is long enough
                        x=rnd.choice(pts)
                        if x!=(c,r): 
                            del s[x]
                            if rnd.random()<.5: s[x]=op
                    for e in EIGHT:
                        if e in(d,(-d[0],-d[1])) or rnd.random()<.6: continue
                        pat=rnd.choice(([op,op,me],[op,op,me],[op,op,op,me],[op,me],[me,me,op],[me,op]))
                        for j,v in enumerate(pat):
                            x=(c+(j+1)*e[0],r+(j+1)*e[1])
                            if inside(*x): s.setdefault(x,v)
                    if rnd.random()<.5: noise(s,{(c,r)}|set(pts),rnd.choice((.05,.2,.4)))
                    one(s,me,(c,r),anypairs(),'constructed: rows',0.05)
def edges(reps):
    """brackets against edges and corners, from every point and direction"""
    for _ in range(reps):
        for c in range(19):
            for r in range(19):
                if 4<c<14 and 4<r<14: continue
                for d in EIGHT:
                    me=rnd.choice((W,B)); op=other(me); s={}
                    for j,v in enumerate([op,op,me]):
                        x=(c+(j+1)*d[0],r+(j+1)*d[1])
                        if inside(*x): s[x]=v
                    # wrap-around traps: stones where a 1-D board would look
                    noise(s,{(c+j*d[0],r+j*d[1]) for j in range(0,4)},rnd.choice((0,.15,.5)))
                    one(s,me,(c,r),anypairs(),'constructed: every border point and direction',0.01)
def into(reps):
    for _ in range(reps):
        c,r=rnd.randint(0,18),rnd.randint(0,18); d=rnd.choice(EIGHT); me=rnd.choice((W,B)); op=other(me); s={}
        for j,v in ((-1,op),(1,me),(2,op)) if rnd.random()<.7 else ((-1,op),(1,me),(2,me),(3,op)):
            x=(c+j*d[0],r+j*d[1])
            if inside(*x): s[x]=v
        noise(s,{(c,r)}|{(c+j*d[0],r+j*d[1]) for j in range(-1,4)},rnd.choice((0,.1,.3,.5)))
        one(s,me,(c,r),anypairs(),'constructed: moving into a bracket',0.02)
def dense(reps):
    for _ in range(reps):
        s={}; noise(s,set(),rnd.choice((.3,.5,.7,.9,.97)))
        free=[(c,r) for c in range(19) for r in range(19) if (c,r) not in s]
        if not free: continue
        g=Game(s,rnd.choice((W,B)),anypairs()); setpos(g)
        if rnd.random()<.15: query(g,'dense')
        p=rnd.choice(free); move(g,p,'random dense positions')
def full(reps):
    """last point of a full board, colours in a pattern without five"""
    for _ in range(reps):
        a=rnd.randint(0,3); flip=rnd.random()<.5
        s={(c,r):(W if ((c+2*(r%2)+a)//2+ (r//2))%2==0 else B) for c in range(19) for r in range(19)}
        if flip: s={k:other(v) for k,v in s.items()}
        for _ in range(rnd.randint(0,3)):
            x=rnd.choice(list(s)); s[x]=other(s[x])
        p=rnd.choice(list(s)); del s[p]
        g=Game(s,rnd.choice((W,B)),anypairs()); setpos(g); query(g,'full'); move(g,p,'last point of the board'); query(g,'full')
scale=float(sys.argv[1]) if len(sys.argv)>1 else 1
R=lambda n:max(1,int(n*scale))
for _ in range(R(150)): playgame('uniform','random games, uniform')
for _ in range(R(150)): playgame('near','random games, near stones')
for _ in range(R(200)): playgame('cap','random games, capture-loving')
for _ in range(R(150)): playgame('anti','random games, capture-avoiding')
subsets(R(60)); rows(R(60)); edges(R(5)); into(R(8000)); dense(R(6000)); full(R(300))
cmds.close(); exp.close()
import json; json.dump(dict(cnt),open('t/counts.json','w'),indent=0,sort_keys=True)
print(NEXP); 
for k in sorted(cnt): print(f"{cnt[k]:>10} {k}")

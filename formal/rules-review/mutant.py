"""Replays the commands with one rule of my own implementation broken, to see that the comparison would notice."""
import sys, myrules as m
from myrules import *
which=sys.argv[1]; LIM=int(sys.argv[2])
src=open('myrules.py').read()
M={'six does not win':("if n >= 5: rowdirs.append((dc, dr))\n            best = max(best, n)\n        five = best >= 5","if n == 5: rowdirs.append((dc, dr))\n            best = max(best, n)\n        five = bool(rowdirs)"),
'three stones captured too':("        for q in taken:","        for (dc, dr) in EIGHT:\n            v=[self.s.get((c+i*dc,r+i*dr)) for i in (1,2,3,4)]\n            if v==[opp,opp,opp,me]: taken+=[(c+i*dc,r+i*dr) for i in (1,2,3)]\n        for q in taken:"),
'one direction missing':("EIGHT = [(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]","EIGHT = [(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1)]"),
'six pairs needed':("self.pairs[me] >= 5","self.pairs[me] >= 6"),
'one move counts at most 7 pairs':("self.pairs[me] += len(ndirs)","self.pairs[me] += min(7,len(ndirs))"),
'edge closes a bracket':("if inside(*e) and self.s.get(a) == opp and self.s.get(b) == opp and self.s.get(e) == me","if self.s.get(a) == opp and self.s.get(b) == opp and (self.s.get(e) == me or not inside(*e))"),
'moving into a bracket loses':("        for q in taken:","        for (dc, dr) in EIGHT:\n            if self.s.get((c-dc,r-dr))==opp and self.s.get((c+dc,r+dr))==me and self.s.get((c+2*dc,r+2*dr))==opp: taken+=[(c,r),(c+dc,r+dr)]\n        for q in set(taken):")}
a,b=M[which]; assert src.count(a)==1; ns={}; exec(src.replace(a,b),ns); G=ns['Game']
cmds=open('t/cmds.txt'); lean=open('t/lean.txt'); g=None; n=d=0
def parse(x):
    bo,t,w,k=x.split(); return G({(i//19,i%19):c for i,c in enumerate(bo) if c!='.'},t,{'W':int(w),'B':int(k)})
for line in cmds:
    f=line.split()
    if f[0]=='S': g=parse(line[2:]); continue
    l=lean.readline().rstrip('\n')
    if f[0]=='M':
        n+=1; g.over=None; me=g.turn; g.place((int(f[1]),int(f[2]))); k=g.key()
        if ("11" if g.over==me else "10")+f" {k[0]} {k[1]} {k[2]} {k[3]}"!=l: d+=1
        g=parse(l[3:])
        if n>=LIM: break
    elif f[0] in 'XG': g=parse(l)
print(f"{which}: {d} of {n} moves differ")

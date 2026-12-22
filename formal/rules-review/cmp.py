import sys
from collections import Counter
a,b=sys.argv[1],sys.argv[2]
n=bad=0; kinds=Counter(); badk=Counter(); last=None; first=[]
prev=None
with open('t/cmds.txt') as c, open(a) as x, open(b) as y:
    for line in c:
        line=line.rstrip('\n'); k=line[0]
        if k=='S': prev=line[2:]; continue
        e=x.readline().rstrip('\n'); l=y.readline().rstrip('\n')
        assert e and l, 'short file'
        n+=1; kinds[k]+=1
        if e!=l:
            bad+=1; badk[k]+=1
            if len(first)<3: first.append((line,prev,e,l))
        if k in 'MXG': prev=e[3:] if k=='M' else e
    assert not x.readline() and not y.readline(), 'extra output'
print('compared',n,dict(kinds),'DIFFERENT',bad,dict(badk))
for f in first: print(*f,sep='\n  ')

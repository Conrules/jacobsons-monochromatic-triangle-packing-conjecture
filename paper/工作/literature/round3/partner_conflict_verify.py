"""Exact elementary C5 partner-conflict bound, standard library only."""
from itertools import combinations
from fractions import Fraction

edges=list(combinations(range(5),2))
red=lambda e:(e[0]-e[1])%5 in (1,4)
conflicts=[(i,j) for i,j in combinations(range(10),2)
           if set(edges[i])&set(edges[j]) and red(edges[i])!=red(edges[j])]
allowed=[(i,j) for i,j in combinations(range(10),2) if (i,j) not in conflicts]
assert len(conflicts)==20 and len(allowed)==25
assert all(sum(e in pair for pair in conflicts)==4 for e in range(10))
worst=[0]*9;checks=0
for pair in allowed:
    outside=[i for i in range(10) if i not in pair]
    for word in range(256):
        z=[int(i in pair) for i in range(10)]
        for j,e in enumerate(outside):z[e]=(word>>j)&1
        F=sum(z[i]*z[j] for i,j in conflicts)
        r=sum(z[i] for i in outside)
        assert 2*F<=5*r,(pair,word,F,r)
        worst[r]=max(worst[r],F);checks+=1
assert checks==6400

# Every attachment's partner pair is allowed; nonclones have disjoint pair.
clones={18,19,5,7,10,14,20,28,9,25}
for word in range(32):
    partners=[i for i,(u,v) in enumerate(edges)
              if ((word>>u)&1)==((word>>v)&1)==int(red((u,v)))]
    assert len(partners)>=2
    assert all(pair in allowed for pair in combinations(partners,2))
    if word in clones:
        assert len(partners)==2 and set(edges[partners[0]])&set(edges[partners[1]])
    else:
        assert any(set(edges[i]).isdisjoint(edges[j]) for i,j in combinations(partners,2))

print('6400 exact cube-vertex tests and 32 attachment tests passed.')
print('Maximum conflict count for outside support sizes 0..8:',worst)
print('Sharp ratio',max(Fraction(worst[r],r) for r in range(1,9)))
print('CONCLUSION: max_allowed(z_i+z_j) <= W - (2/5)*F for every z in [0,1]^10.')

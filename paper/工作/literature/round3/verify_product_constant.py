"""Independent standard-library exact verifier for Q >= 3/10 min d_i."""
from pathlib import Path
from itertools import product
import json
data=json.loads(Path(__file__).with_name('product_certificate_8_3_10.json').read_text(encoding='utf8'))
assert (data['m'],data['N'],data['D'])==(8,3,10)
m=8;clones=[(18,19),(5,7),(10,14),(20,28),(9,25)]
for i,(a,b) in enumerate(clones):assert a^b==1<<i
values={}
for k in product(range(m+1),repeat=5):
    q=m**5
    for a,b in clones:
        for word in (a,b):
            term=1
            for j in range(5):term*=k[j] if word>>j&1 else m-k[j]
            q-=term
    ds=[]
    for i,(word,_) in enumerate(clones):
        ds.append(sum(m-k[j] if word>>j&1 else k[j] for j in range(5) if j!=i))
    values[k]=[10*q-3*m**4*d for d in ds]
corners=list(product((0,1),repeat=5));checked=0;minimum=None
assert len(data['choice'])==m**5
for lo,typ in zip(product(range(m),repeat=5),data['choice']):
    assert isinstance(typ,int) and 0<=typ<5
    for eps in corners:
        v=values[tuple(a+b for a,b in zip(lo,eps))][typ]
        assert v>=0,(lo,typ,eps,v)
        minimum=v if minimum is None else min(minimum,v)
        checked+=1
assert checked==1048576
print('STANDARD_LIBRARY_EXACT_CHECKS',checked,'MINIMUM_INTEGER_MARGIN',minimum)
print('PROVED: Q >= (3/10)*min_i d_i')

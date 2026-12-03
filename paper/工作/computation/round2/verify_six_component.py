"""Independent standard-library verifier of the two-edge-weight certificates."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
import json
from pathlib import Path

from verify_independent import decode, graph_catalog, permutations_of_edges, rooted_extension, submask


FOUR=['C?', 'C@', 'CB', 'C`', 'CJ', 'CF', 'Ck', 'CN', 'Cl', 'C|', 'C~']


def flag_marks(r,h,include_root=False):
    pairs=[e for e in combinations(range(r+h),2) if e[1]>=r]
    marks=pairs+list(combinations(range(r),2)) if include_root else pairs
    permu=[]
    for aux in permutations(range(r,r+h)):
        s=tuple(range(r))+aux
        permu.append([pairs.index(tuple(sorted((s[i],s[j])))) for i,j in pairs])
    reps={}
    for mask in range(1<<len(pairs)):
        for orig in range(-1,len(marks)):
            reps[(mask,orig)]=min((submask(mask,p),p.index(orig) if 0<=orig<len(pairs) else orig)
                                  for p in permu)
    indices={c:i for i,c in enumerate(sorted(set(reps.values())))}
    return pairs,{c:indices[v] for c,v in reps.items()},len(indices)


def marked_small_type(codes,s):
    ps=permutations_of_edges(s); ds=s*(s-1)//2
    marked={}
    index=0
    for code in codes:
        g=decode(code,s)
        autos=[p for p in ps if submask(g,p)==g]
        orbits=sorted({tuple(sorted(set(p[i] for p in autos))) for i in range(ds)})
        labels={j:index+i for i,orbit in enumerate(orbits) for j in orbit}
        index+=len(orbits)
        for p in ps:
            view=submask(g,p)
            for i,pi in enumerate(p):
                val=labels[pi]
                if (view,i) in marked:assert marked[view,i]==val
                marked[view,i]=val
    return marked,index


def verify(src,return_coefficients=False):
    k=src['k'];d=k*(k-1)//2
    c=Fraction(str(src['bound']))
    assert 0<c<=Fraction(1,6)
    pairs=list(combinations(range(k),2))
    tris=[[pairs.index(side) for side in combinations(t,2)] for t in combinations(range(k),3)]
    terms=[()]+[(i,) for i in range(d)]+list(combinations_with_replacement(range(d),2))
    termid={t:i for i,t in enumerate(terms)}
    def ix(*args):
        return termid[tuple(sorted(args))]
    codes=src['graphs']; ng=len(codes)
    masks=[decode(g,k) for g in codes]
    sums=[[0]*len(terms) for _ in codes]
    y=dict(src['weights'])
    assert len(y)==len(src['weights']) and all(type(v) is int and v>0 for v in y.values())
    row=0
    def acc(co,items):
        nonlocal row
        mult=y.get(row,0);row+=1
        if mult:
            for j,val in items:co[j]+=mult*val
    for mask,co in zip(masks,sums):
        for j in range(d):acc(co,[(ix(j),1),(0,-1)])
        for j,f in combinations_with_replacement(range(d),2):
            acc(co,[(ix(j,f),1),(ix(j),-1)])
            if j!=f:acc(co,[(ix(j,f),1),(ix(f),-1)])
            acc(co,[(ix(j),1),(ix(f),1),(ix(j,f),-1),(0,-1)])
        for t in tris:
            if submask(mask,t) not in (0,7):continue
            base=[(0,1)]+[(ix(j),-1) for j in t]
            acc(co,base)
            for e in range(d):
                prod=[(ix(e),1)]+[(ix(e,j),-1) for j in t]
                acc(co,prod);acc(co,base+[(j,-v) for j,v in prod])
        if src.get('triangle_products'):
            monochrome=[t for t in tris if submask(mask,t) in (0,7)]
            for ta,tb in combinations(monochrome,2):
                acc(co,[(0,-1)]+[(ix(j),1) for j in ta+tb]+
                       [(ix(a,b),-1) for a in ta for b in tb])
    # Turan on the K6-free graph of edges with weight below 1/3.
    yt=y.get(row,0);row+=1
    for co in sums:
        co[0]+=yt*d
        for j in range(d):
            co[ix(j)]-=20*yt;co[ix(j,j)]+=15*yt
    if src.get('halfgrid'):
        yh=y.get(row,0);row+=1
        for co in sums:
            co[0]+=yh*4*d
            for j in range(d):
                co[ix(j)]-=35*yh;co[ix(j,j)]+=15*yh
    # Degree-zero and degree-one multipliers on the disjoint k-2 vertices.
    small=src.get('test_graphs',FOUR)
    c0=graph_catalog(small,k-2)
    c1,nmarks=marked_small_type(small,k-2)
    nt=2*(len(small)+nmarks)
    def eqmul(test,color):
        r0=row+2*test+color
        return y.get(r0,0)-y.get(r0+nt,0)
    for mask,co in zip(masks,sums):
        for j,e in enumerate(pairs):
            ds=[f for f,g in enumerate(pairs) if set(g).isdisjoint(e)]
            h=submask(mask,ds);color=(mask>>j)&1
            a,b=eqmul(c0[h],0),eqmul(c0[h],1)
            co[0]-=c.numerator*(a+b)
            co[ix(j)]+=c.denominator*(b if color else a)
            for loc,f in enumerate(ds):
                ht=len(small)+c1[h,loc]
                a,b=eqmul(ht,0),eqmul(ht,1)
                co[ix(f)]-=c.numerator*(a+b)
                co[ix(j,f)]+=c.denominator*(b if color else a)
    row+=2*nt
    form={}
    def add_form(key,vec,mul):
        n=len(vec)
        if key not in form:form[key]=[[0]*n for _ in vec]
        mat=form[key]; assert len(mat)==n
        for a,v in enumerate(vec):
            for b,w in enumerate(vec):
                mat[a][b]+=mul*v*w
    for ci,(key,vec) in enumerate(src['cuts']):
        mult=y.get(row+ci,0)
        assert all(type(v) is int for v in vec)
        if key[0]=='local':
            i=key[1];assert 0<=i<ng and len(vec)==d+1
            co=sums[i]
            for a in range(-1,d):
                for b in range(-1,d):
                    co[ix(*(v for v in (a,b) if v>=0))]-=mult*vec[a+1]*vec[b+1]
        elif key[0] in ('marked','marked-all'):
            _,r,code=key
            add_form(('M' if key[0]=='marked-all' else 'm',r,code,0),vec,-mult)
        elif key[0]=='root':
            _,(r,code),e,kind=key
            rpair=list(combinations(range(r),2))
            if kind=='triangle':
                t=list(combinations(range(r),3))[e]
                js=[rpair.index(edge) for edge in combinations(t,2)]
                assert submask(code,js) in (0,7)
                settings=[(-1,1)]+[(j,-1) for j in js]
            elif kind=='plain':
                assert e==-1;settings=[(-1,-1)]
            else:
                assert kind in ('z','1-z') and 0<=e<len(rpair)
                settings=[(e,-1)] if kind=='z' else [(-1,-1),(e,1)]
            for f,sign in settings:add_form(('r',r,code,f),vec,mult*sign)
        else:raise ValueError(key)
    row+=len(src['cuts'])
    assert all(0<=rr<row for rr in y)
    schemes=[]
    for kind,r in sorted({(key[0],key[1]) for key in form}):
        h=(k-r)//2
        assert k-r==2*h and h>=1
        if kind=='r':fp,canon,count=rooted_extension(r,h)
        else:fp,canon,count=flag_marks(r,h,kind=='M')
        aa=[pairs.index(e) for e in fp]
        bb=[pairs.index((a if a<r else a+h,b+h)) for a,b in fp]
        rp=[pairs.index(e) for e in combinations(range(r),2)]
        tables=defaultdict(list)
        for (kk,rr,cc,idx),mat in form.items():
            if (kind,r)!=(kk,rr):continue
            assert len(mat)==count
            out=ix() if idx==-1 or kind in ('m','M') else ix(rp[idx])
            tables[cc].append((out,mat))
        schemes.append((kind,canon,aa,bb,rp,tables))
    @lru_cache(maxsize=1200)
    def labeled_terms(mask):
        result=defaultdict(int)
        for kind,canon,aa,bb,rp,tables in schemes:
            ms=tables.get(submask(mask,rp))
            if not ms:continue
            a,b=submask(mask,aa),submask(mask,bb)
            if kind=='r':
                for j,m in ms:result[j]+=m[canon[a]][canon[b]]
            else:
                for _,m in ms:
                    aedges=aa+rp if kind=='M' else aa
                    bedges=bb+rp if kind=='M' else bb
                    for i,e in enumerate([-1]+aedges):
                        f1=canon[a,i-1]
                        for j,f in enumerate([-1]+bedges):
                            out=ix(*(t for t in (e,f) if t>=0))
                            result[out]+=m[f1][canon[b,j-1]]
        return tuple((j,v) for j,v in result.items() if v)
    ps=permutations_of_edges(k)
    turns=[[ix(*(p[v] for v in t)) for t in terms] for p in ps]
    covered=set()
    canonical={g:i for i,g in enumerate(masks)}
    disjoint_set=list(range(ng*len(terms)))
    def find(j):
        while disjoint_set[j]!=j:
            disjoint_set[j]=disjoint_set[disjoint_set[j]]
            j=disjoint_set[j]
        return j
    def join(a,b):
        a,b=find(a),find(b)
        if a!=b:disjoint_set[b]=a
    for gi,(mask,co) in enumerate(zip(masks,sums)):
        orbit=set()
        for phi,tperm in zip(ps,turns):
            cm=submask(mask,phi)
            orbit.add(cm)
            if src.get('color_symmetric'):
                for conjugate in (cm,cm^((1<<d)-1)):
                    other=canonical.get(conjugate)
                    if other is not None:
                        for j,tj in enumerate(tperm):
                            join(len(terms)*gi+tj,len(terms)*other+j)
            for j,v in labeled_terms(cm):
                co[tperm[j]]+=v
        assert covered.isdisjoint(orbit)
        covered.update(orbit)
    assert len(covered)==1<<d
    if return_coefficients:
        return sums,[find(j) for j in range(ng*len(terms))]
    if src.get('color_symmetric'):
        totals=defaultdict(int)
        group=defaultdict(set)
        for i,co in enumerate(sums):
            off=i*len(terms);pid=find(off)
            for a,val in enumerate(co):
                tg=find(off+a);totals[tg]+=val
                if a:group[pid].add(tg)
        residuals=[totals[m]+sum(min(0,totals[t]) for t in ids) for m,ids in group.items()]
    else:
        residuals=[co[0]+sum(min(0,b) for b in co[1:]) for co in sums]
    assert min(residuals)>0 and min(residuals)==src['min_residual']
    assert max(residuals)==src['max_residual']
    print('Degree-two certificate verified with integer arithmetic:',
          'per edge',c,'classes',ng,'labeled colorings',len(covered),'strict residual',min(residuals),
          'cuts',len(src['cuts']),'integer multipliers',len(y))


if __name__=='__main__':
    p=ArgumentParser();p.add_argument('file',type=Path)
    verify(json.loads(p.parse_args().file.read_text(encoding='utf-8')))

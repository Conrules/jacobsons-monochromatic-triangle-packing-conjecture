"""Independent integer verification. Anchor rows are COUNTEREXAMPLE hypotheses.

Their mathematical justification is literature/round3/anchor_improvement_proof.md
and the root third-round audited quantitative local theorem, conditional on both
actual monochromatic packing costs < 1/20. This normalized form uses
2D*S+(D+N)*W-2(D+N), with 0<N/D<=3/200000.
This verifier does not assert them for arbitrary feasible covers.
"""
import sys,json,argparse
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'round2'))
from itertools import combinations,combinations_with_replacement
from collections import defaultdict
from fractions import Fraction
from verify_six_component import verify as core_verify
from verify_independent import decode

def anchor_coefficients(src):
    pairs=list(combinations(range(6),2));terms=[()]+[(i,) for i in range(15)]+list(combinations_with_replacement(range(15),2));ix={t:i for i,t in enumerate(terms)}
    D=src['anchor_denominator'];N=src['anchor_numerator']
    assert type(N)is int and type(D)is int and 0<Fraction(N,D)<=Fraction(3,200000)
    q=src['anchor_root_coefficient'];assert q=='normalized'
    aw=dict(src['anchor_weights']);assert len(aw)==len(src['anchor_weights'])
    assert all(type(i)is int and 0<=i<6 and type(w)is int and w>0 for i,w in aw.items())
    result=[]
    for code in src['graphs']:
        mask=decode(code,6);co=[0]*len(terms)
        for free in range(6):
            roots=[i for i in range(6) if i!=free]
            rootedges=[e for e,(u,v) in enumerate(pairs) if free not in (u,v)]
            red=[e for e in rootedges if (mask>>e)&1];blue=[e for e in rootedges if e not in red]
            if any(sum(i in pairs[e] for e in red)!=2 for i in roots):continue
            attach=[e for e in range(15) if e not in rootedges]
            h=[((),-2*(D+N))]+[((e,),D+N) for e in rootedges]+[((e,),2*D) for e in attach]
            factors=[[((),1)], [((e,),1) for e in red], [((e,),1) for e in blue],[((),5)]+[((e,),-1) for e in red],[((),5)]+[((e,),-1) for e in blue],[((),10)]+[((e,),-1) for e in rootedges]]
            for row,m in aw.items():
                for ta,a in h:
                    for tb,b in factors[row]:co[ix[tuple(sorted(ta+tb))]]-=m*a*b
        result.append(co)
    return result

def verify(src):
    assert src['proof_type']=='counterexample_anchor_normalized' and src['bound']=='1/10'
    sums,labels=core_verify(src,return_coefficients=True)
    ac=anchor_coefficients(src)
    for co,row in zip(sums,ac):
        for j,v in enumerate(row):co[j]+=v
    totals=defaultdict(int);groups=defaultdict(set);stride=136
    for gi,co in enumerate(sums):
        p=labels[gi*stride]
        for j,v in enumerate(co):
            q=labels[gi*stride+j];totals[q]+=v
            if j:groups[p].add(q)
    residuals=[totals[p]+sum(min(0,totals[q]) for q in qs) for p,qs in groups.items()]
    assert min(residuals)>0
    assert (min(residuals),max(residuals))==(src['min_residual'],src['max_residual'])
    print('COUNTEREXAMPLE ANCHOR CERTIFICATE VERIFIED: strict residual',min(residuals),'classes',len(sums),'anchor multipliers',src['anchor_weights'])
    return True

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('certificate',type=Path);a=p.parse_args();verify(json.loads(a.certificate.read_text(encoding='utf-8')))

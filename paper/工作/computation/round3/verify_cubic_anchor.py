"""Independent standard-library exact verifier for cubic anchor certificates.

The extra anchor rows/PSD require the audited strict-counterexample hypothesis.
They are NOT asserted for arbitrary feasible triangle covers. The ordinary
localizers are valid for all covers. All integer arithmetic is unbounded.
"""
from pathlib import Path
from itertools import combinations,combinations_with_replacement,permutations
from collections import defaultdict
from fractions import Fraction
import sys,json,argparse
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent));sys.path.insert(0,str(HERE.parent/'round2'))
from verify_six_component import verify as core_verify
from verify_independent import decode,permutations_of_edges,submask
from verify_anchor_normalized import anchor_coefficients

def product(a,b):
    out=defaultdict(int)
    for ta,va in a.items():
        for tb,vb in b.items():out[tuple(sorted(ta+tb))]+=va*vb
    return {t:v for t,v in out.items() if v}

def square(vector,variables):
    p={():vector[0]}
    p.update({(e,):v for e,v in zip(variables,vector[1:]) if v})
    return product(p,p)

def cubic_coefficients(src):
    pairs=list(combinations(range(6),2));terms=[()]+[(i,) for i in range(15)]+list(combinations_with_replacement(range(15),2))+list(combinations_with_replacement(range(15),3));tid={t:i for i,t in enumerate(terms)}
    masks=[decode(c,6) for c in src['graphs']];hosts=[]
    for gi,mask in enumerate(masks):
        if any(all(sum((mask>>pairs.index(tuple(sorted((v,w)))))&1 for w in range(6) if w!=v and w!=free)==2 for v in range(6) if v!=free) for free in range(6)):hosts.append(gi)
    assert hosts==src['host_indices']==[23,51,74,76,98,100,118,134]
    co=[[0]*len(terms) for _ in hosts]
    def add(gi,poly,mult):
        for t,v in poly.items():co[gi][tid[t]]+=mult*v
    linear=dict(src.get('cubic_linear_weights',[]));assert len(linear)==len(src.get('cubic_linear_weights',[]))
    anchorprod=dict(src.get('cubic_anchor_products_weights',[]));assert len(anchorprod)==len(src.get('cubic_anchor_products_weights',[]))
    assert all(type(i)is int and i>=0 and type(v)is int and v>0 for i,v in list(linear.items())+list(anchorprod.items()))
    all_facets=[];row=0
    for gi,host in enumerate(hosts):
        mask=masks[host]
        facets=[{(e,):1} for e in range(15)]+[{():1,(e,):-1} for e in range(15)]
        for tri in combinations(range(6),3):
            edges=[pairs.index(e) for e in combinations(tri,2)]
            if submask(mask,edges) in (0,7):facets.append({():-1,**{(e,):1 for e in edges}})
        all_facets.append([{():1}]+facets)
        seen=set()
        for which in combinations(range(len(facets)),3):
            pol=product(product(facets[which[0]],facets[which[1]]),facets[which[2]])
            tag=tuple(sorted(pol.items()))
            if tag in seen:continue
            seen.add(tag)
            if row in linear:add(gi,pol,-linear[row])
            row+=1
    assert row==43842 and all(i<row for i in linear)
    N,D=src['anchor_numerator'],src['anchor_denominator']
    assert type(N)is int and type(D)is int and 0<Fraction(N,D)<=Fraction(3,200000)
    anchor_forms=[]
    for key,v,w in src.get('cubic_cuts',[]):
        assert type(w)is int and w>0 and all(type(a)is int for a in v)
        if key[0]=='cubic_local':
            _,gi,fi=key;assert 0<=gi<8 and 0<=fi<len(all_facets[gi]) and len(v)==16
            add(gi,product(all_facets[gi][fi],square(v,range(15))),-w)
        else:
            assert key==['anchor_local',N,D] or key==('anchor_local',N,D)
            assert len(v)==11;anchor_forms.append((v,w))
    rootpairs=list(combinations(range(5),2));rootfacets=[{(e,):1} for e in range(10)]+[{():1,(e,):-1} for e in range(10)]
    products=[product(rootfacets[i],rootfacets[j]) for i,j in combinations_with_replacement(range(20),2)]
    assert all(i<len(products) for i in anchorprod)
    cycle={tuple(sorted((i,(i+1)%5))) for i in range(5)}
    embeddings=0
    for gi,host in enumerate(hosts):
        mask=masks[host]
        for phi in permutations(range(6)):
            def edge(a,b):return pairs.index(tuple(sorted((phi[a],phi[b]))))
            if any(bool((mask>>edge(a,b))&1)!=(pair in cycle) for pair in rootpairs for a,b in [pair]):continue
            embeddings+=1;mapped=[edge(a,b) for a,b in rootpairs];attached=[edge(i,5) for i in range(5)]
            H={():-2*(D+N),**{(e,):D+N for e in mapped},**{(e,):2*D for e in attached}}
            for row,w in anchorprod.items():
                pol={tuple(sorted(mapped[e] for e in t)):v for t,v in products[row].items()}
                add(gi,product(H,pol),-w)
            for vec,w in anchor_forms:add(gi,product(H,square(vec,mapped)),-w)
    assert embeddings==100
    conflict_weights=dict(src.get('conflict_weights',[]))
    assert len(conflict_weights)==len(src.get('conflict_weights',[]))
    assert all(type(i)is int and 0<=i<6 and type(w)is int and w>0 for i,w in conflict_weights.items())
    # Independent labelled-root construction: each unordered root set occurs
    # exactly ten times among embeddings of the prescribed red five-cycle.
    extra=[[0]*len(terms) for _ in hosts]
    for gi,host in enumerate(hosts):
        mask=masks[host]
        for phi in permutations(range(6)):
            def edge(a,b):return pairs.index(tuple(sorted((phi[a],phi[b]))))
            if any(bool((mask>>edge(a,b))&1)!=(pair in cycle) for pair in rootpairs for a,b in [pair]):continue
            mapped=[edge(a,b) for a,b in rootpairs]
            attached=[edge(i,5) for i in range(5)]
            red=[edge(a,b) for a,b in cycle];blue=[e for e in mapped if e not in red]
            pol={():-10*(D+N),**{(e,):5*(D+N) for e in mapped},**{(e,):10*D for e in attached}}
            for vertex in range(5):
                plus=[edge(vertex,j) for j in range(5) if j!=vertex and tuple(sorted((vertex,j))) in cycle]
                minus=[edge(vertex,j) for j in range(5) if j!=vertex and tuple(sorted((vertex,j))) not in cycle]
                for e in plus:
                    for f in minus:pol[tuple(sorted((e,f)))]=-2*(D+N)
            multipliers=[{():1},{(e,):1 for e in red},{(e,):1 for e in blue},{():5,**{(e,):-1 for e in red}},{():5,**{(e,):-1 for e in blue}},{():10,**{(e,):-1 for e in mapped}}]
            for row,w in conflict_weights.items():
                for term,value in product(pol,multipliers[row]).items():extra[gi][tid[term]]-=w*value
    for gi in range(len(hosts)):
        for j,v in enumerate(extra[gi]):
            assert v%10==0
            co[gi][j]+=v//10
    return co,hosts,terms

def verify(src,return_coefficients=False,allow_general_bound=False):
    assert src['proof_type'] in ('cubic_counterexample_anchor','cubic_universal')
    assert src['color_symmetric']
    if allow_general_bound or src['proof_type']=='cubic_universal':
        assert not src.get('anchor_weights') and not src.get('cubic_anchor_products_weights') and not src.get('conflict_weights')
        assert all(key[0]!='anchor_local' for key,v,w in src.get('cubic_cuts',[]))
    else:assert src['bound']=='1/10' and not src['halfgrid']
    core,base_labels=core_verify(src,return_coefficients=True)
    anchor=anchor_coefficients(src)
    for a,b in zip(core,anchor):
        for j,v in enumerate(b):a[j]+=v
    cubic,hosts,terms=cubic_coefficients(src)
    flat=[v for row in core for v in row]+[v for row in cubic for v in row]
    if return_coefficients:return flat
    n6=156*136;stride=len(terms);parent=list(range(len(flat)))
    parent[:n6]=base_labels
    def find(i):
        while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
        return i
    def join(i,j):
        i,j=find(i),find(j)
        if i!=j:parent[j]=i
    for gi,host in enumerate(hosts):
        for j in range(136):join(host*136+j,n6+gi*stride+j)
    masks=[decode(src['graphs'][host],6) for host in hosts];lookup={mask:gi for gi,mask in enumerate(masks)};tid={t:i for i,t in enumerate(terms)}
    for gi,mask in enumerate(masks):
        for perm in permutations_of_edges(6):
            view=submask(mask,perm)
            targets=[lookup[v] for v in (view,view^32767) if v in lookup]
            if not targets:continue
            turn=[tid[tuple(sorted(perm[e] for e in term))] for term in terms]
            for other in targets:
                for j,tj in enumerate(turn):join(n6+gi*stride+tj,n6+other*stride+j)
    total=defaultdict(int);groups=defaultdict(set)
    for i,v in enumerate(flat):total[find(i)]+=v
    for gi in range(156):
        p=find(gi*136)
        for j in range(1,136):groups[p].add(find(gi*136+j))
    for gi,host in enumerate(hosts):
        p=find(host*136)
        for j in range(1,stride):groups[p].add(find(n6+gi*stride+j))
    values=[total[p]+sum(min(0,total[j]) for j in js) for p,js in groups.items()]
    assert min(values)>0 and (min(values),max(values))==(src['min_residual'],src['max_residual'])
    label='CUBIC UNIVERSAL' if src['proof_type']=='cubic_universal' else 'CUBIC COUNTEREXAMPLE ANCHOR'
    print(label,'CERTIFICATE VERIFIED WITH UNBOUNDED INTEGER ARITHMETIC:',len(groups),'mass groups, strict residual',min(values),'cubic squares',len(src.get('cubic_cuts',[])))
    return True

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('certificate',type=Path);a=p.parse_args();verify(json.loads(a.certificate.read_text(encoding='utf-8')))

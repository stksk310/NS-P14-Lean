"""Sharp finite worst-case relative error for full versus incomplete lists.
For any menu of positive rational arguments select an optimal sub-menu of
at most two arguments. Optional --all-layers computes the exact threshold
for distinguishing arbitrary omission counts, by full matrix enumeration.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import comb

def cap(L,z):
    z=F(z)
    u=1+z
    return ((L-1)*z-1)*u**(L-1)/z+u/z+u*z**(L-3)*(L-2+2*z)

def column(L,z):
    # Start with D=0. Successive differences use a cumulative binomial sum.
    z=F(z)
    u=1+z
    U=u**L
    value=(L*z-1)*U/z+u/z
    partial=0
    term=F(1)
    for d in range(L):
        partial+=term
        value+=u*partial-U
        yield value
        term=term*z*(L-d)/(d+1)

def select(L,menu):
    zs=tuple(dict.fromkeys(map(F,menu)))
    if L<5 or not zs or min(zs)<=0:raise ValueError('Need L>=5 and positive readings.')
    ratios={}
    for z in zs:
        C=cap(L,z)
        ratios[z]=[x/C for x in column(L,z)]
    worst=[max(row) for row in zip(*ratios.values())]
    k=min(worst)
    residues=[j+1 for j,x in enumerate(worst) if x==k]
    intervals={}
    for z,values in ratios.items():
        bad=[i for i,x in enumerate(values) if x<k]
        if not bad:
            chosen=[z]
            break
        intervals[z]=(bad[0],bad[-1])
    else:
        chosen=[max(zs,key=lambda z:intervals[z][0]),min(zs,key=lambda z:intervals[z][1])]
    assert min(map(max,zip(*(ratios[x] for x in chosen))))==k
    return (k-1)/(k+1),chosen,residues

def certify(L,K,a,b):
    """Return the finite error threshold and a separating level for normalized scores."""
    a,b=F(a),F(b)
    if not (L>=5 and 0<a<b and 1<=K<=L//6):
        raise ValueError('Need 0 < a < b and 1 <= K <= L/6.')
    def terms(z):
        u=1+z
        c=(1-u**(1-L))/z
        C=1+u*(2+max(1,1/z)*(1+4*z+4*z*z+z**3)/u**2)
        return c,C
    x,X=terms(a)
    y,Y=terms(b)
    lower=1-(x+a*y+(X+a*Y)*(K-1))/L
    upper=(1-(x-X*K)/L)/(1+a)+a*(1-(y-Y*K)/L)/(1+b)
    if upper>=lower:return None
    return (lower-upper)/(lower+upper),2*lower*upper/(lower+upper)

def count(L,K,x,y,a,b,error=0):
    result=certify(L,K,a,b)
    if result is None or not 0<=error<result[0]:return None
    if min(x,y)<=0:raise ValueError('Positive scores required.')
    u,v=1+F(a),1+F(b)
    level=result[1]
    x0=F(x)/(L*u**L)
    y0=F(a)*F(y)/(L*v**L)
    for j in range(K):
        if x0+y0>level:return j
        x0*=u
        y0*=v
    return K

def all_layers(L,menu,p=2,interval=False):
    from layers import candidates,compute_table,char_ok
    if L<2 or not menu or min(menu)<=0 or not char_ok(p):raise ValueError('Invalid inputs.')
    readings=[{},{}]
    for t in range(L):
        for H in combinations(range(1,L),t):
            I=tuple(i for i in range(L+1) if i not in H)
            for m,b in candidates(I,interval):
                out=compute_table(tuple(m+b*j for j in I),p)
                if out is None:continue
                for j,B in enumerate(out):
                    B=tuple(B+[0]*t)
                    readings[j].setdefault((t,B),(m,b,H))
    for mode,values in zip(('local','cone'),readings):
        scores={key:[sum(v*z**i for i,v in enumerate(key[1])) for z in map(F,menu)] for key in values}
        def dist(c,d):
            return max(abs(x-y)/(x+y) for x,y in zip(scores[c],scores[d]))
        eps,c,d=min((dist(c,d),c,d) for c,d in combinations(scores,2) if c[0]!=d[0])
        yield mode,eps,(c,values[c]),(d,values[d])

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('L',type=int)
    p.add_argument('menu',nargs='+',type=F)
    p.add_argument('--all-layers',action='store_true')
    p.add_argument('--prime',type=int,default=2)
    p.add_argument('--interval',action='store_true')
    p.add_argument('--max-holes',type=int)
    p.add_argument('--values',nargs=2,type=F,help='Raw polynomial values, with --max-holes')
    p.add_argument('--error',type=F,default=F(0))
    a=p.parse_args()
    if a.all_layers:
        for row in all_layers(a.L,a.menu,a.prime,a.interval):print(*row)
    elif a.max_holes is not None:
        if len(a.menu)!=2:p.error('Give two increasing arguments.')
        K=a.max_holes
        res=certify(a.L,K,*a.menu)
        print('Sufficient tolerance, strict',float(res[0]) if res else 'inconclusive')
        if a.values:
            n=count(a.L,K,*a.values,*a.menu,error=a.error)
            print('Count under the stated assumptions',n if n is not None else 'inconclusive')
    else:
        eps,pair,ds=select(a.L,a.menu)
        print('Sharp full-versus-incomplete tolerance, strict',float(eps))
        if a.L<=100:print('Exact value',eps)
        print('Optimal sub-menu',*pair,'closest D',*ds)

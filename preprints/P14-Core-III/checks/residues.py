"""Check the new residue estimates directly on words and on tangent cones.
Run with python -B -m checks.residues. No corner-counting formula is used
to compute the endpoint socle. All word offsets are ordinary integers.
"""
from math import gcd, comb
from itertools import combinations
from collections import Counter
from .koszul import model, rank

def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)

def words(v,Y):
    A = (0,*Y,v)
    t = v-1-len(Y)
    # Build all sums degree by degree, including the two endpoints.
    prev, ell, Q = {0}, {0:0}, {(0,0)}
    for n in range(1,t+3):
        nxt = {a+b for a in prev for b in A}
        for w in nxt:
            ell.setdefault(w%v,n)
            if w not in prev and w-v not in prev:
                Q.add((n,w))
        prev = nxt
    require(len(ell)==v and max(n for n,w in Q)<=t+1, v,Y)
    return Q,ell

def missing_rows(Y,Q):
    # Actual wedge-deletion matrices over F_2, including all output degrees.
    out = sorted(x for x in Q if x[0]>=2)
    h = len(Y)
    K = []
    for i in range(1,h+1):
        labels = {(d,b,w):n for n,(d,b,w) in enumerate(
            (d,b,w) for d,b in out for w in combinations(Y,i))}
        def cols():
            for w in combinations(Y,i+1):
                for d,b in Q:
                    if d==0:
                        continue
                    a = 0
                    for j,x in enumerate(w):
                        k = labels.get((d+1,b+x,w[:j]+w[j+1:]))
                        if k is not None:
                            a |= 1<<k
                    yield a
        K.append(len(labels)-rank(cols()))
    return K

def cones(v,Y,m,b):
    g = tuple(m+b*j for j in (0,*Y,v))
    _,degree,bound,_ = model(g)
    # The degree cutoff covers every class killed by the first letter.
    # An exponent of order n is at most n times the largest generator.
    count = 0
    for a in range(bound*g[-1]+1):
        n = degree(a)
        if 0 <= n <= bound and degree(a+m)>n+1 and degree(a+g[-1])>n+1:
            count += 1
    return count

def run():
    data=Counter()
    for v in range(4,14):
        for h in range(1,v-2):
            for Y in combinations(range(1,v),h):
                if gcd(v,*Y)>1:
                    continue
                t=v-h-1
                Q,ell=words(v,Y)
                Z=sum(ell.values())-v+1
                N=len(Q)-h-1
                M=comb(v,2)-comb(h+2,2)
                require(t<=N<=t+Z and sum(n==2 for n,w in Q)<=2*t,v,Y)
                data['residue sets']+=1
                if h==2:
                    sig=sum(all((n+1,w+x) not in Q for x in Y) for n,w in Q)
                    require(2*sig<v,v,Y,sig)
                    require(N+max(sig,2)-2+Z-2<=M,v,Y)
                    if v%2==0 and (Y[1]-Y[0])*2==v:
                        require(sig==(v//2+2)//2,v,Y,sig)
                        data['alternating parity tests']+=1
                if v<=10 or h<=3:
                    K=missing_rows(Y,Q)
                    for j,k in enumerate(K):
                        require(k+(Z-2)*comb(h,j)<=M*comb(h,j),v,Y,j,k,Z,M)
                    data['exterior degrees']+=len(K)
                if v>10:
                    continue
                for m in range(v+2,2*v+3):
                    for b in (1,2):
                        if gcd(m,b)>1:
                            continue
                        R=cones(v,Y,m,b)
                        require(0<=R<=Z-2,v,Y,m,b,R,Z)
                        data['socles']+=1
                        data['nonzero socles']+=int(R>0)
                        data['positive and sharp']+=int(R==Z-2 and R>0)
    require(cones(7,(1,5,6),9,1)==1,"sharp example")
    for k in sorted(data):
        print(k, '=', data[k])
if __name__=='__main__':
    run()

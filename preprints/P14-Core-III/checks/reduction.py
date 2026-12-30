"""Finite consistency checks for the proofs of the endpoint reduction.
Run python3 -B -m checks.reduction in the release directory.
"""
from fractions import Fraction as F
from math import comb, gcd
from itertools import combinations
from .estimates import direct_rank
from .endpoints import C
from .koszul import profile
from .residues import words, missing_rows


def loss():
    count = 0
    for v in range(4, 51):
        h = v-2
        for D in range(1, v+1):
            d = min(v-1,max(2,D))
            U = profile(v,d)
            V = profile(v,D)
            for i in range(1, h+1):
                B = C(h,i-1)
                full = min(D*C(v-1,i), (v-D)*C(v-1,i-1))
                sub = min(D*C(h,i), (v-D)*B)
                assert full-sub == (D*B if D<=i else (v-D)*C(h,i-2))
                assert full-sub <= i*B and (full-sub == i*B) == (D==i)
                for a in range(2, v-1):
                    S = C(a-1,h-i)+C(v-a-1,h-i)
                    gap = v*B-full+sub-S
                    assert gap >= B+i*C(h,i)-S >= B
                    assert gap >= B+v-4
                    assert gap == V[i-1]+sub-S
                    if v>=5:
                        assert gap >= U[i-1]+(v-4)*(i==min(h,d))
                        prior = 0 if i==1 else V[i-2]+min(D*C(h,i-1),(v-D)*C(h,i-2))-C(a-1,h-i+1)-C(v-a-1,h-i+1)
                        assert gap+prior>=min(C(v,i),C(v,i-1))+v-4
                        if i==h:
                            assert V[h]>=U[h]
                            assert gap+V[h]>=v+v-4
                            if D==h:
                                assert gap==B+v-4 and gap+V[h]==v+v-4
                            if D==h+1:
                                assert V[h]==1
                    count += 1
    print(f'{count} interior bounds through v=50, including sharp rank, Betti and weighted margins for v>=5.')


def wedge_rank(cols, letters, image, i, p):
    def vectors():
        for a in cols:
            for w in combinations(letters, i):
                out = {}
                for j,x in enumerate(w):
                    b = image(x,a)
                    if b is not None:
                        out[b,w[:j]+w[j+1:]] = (-1)**j
                yield out
    return direct_rank(vectors(),p)


def pencils():
    count = extended = 0
    for v in range(3,11):
        h = v-2
        for r in range(1,v):
            s = v-r
            # Restore row one and letter one, retaining only columns in P_r.
            cols = [0,*range(2,r+1)]
            def act(t,a):
                j = t-a
                return j if 0 <= j <= s else None
            for p in (2,3,5):
                for i in [r,r+1]:
                    rank = wedge_rank(cols,range(1,v),act,i,p)
                    assert rank == r*C(v-1,i)
                    if i==r+1:
                        def drop(t,a):
                            k=act(t,a)
                            return k if k!=1 else None
                        assert wedge_rank(cols,range(1,v),drop,i,p)==rank
                    extended += 1
                # Original two edge arrays, before reindexing, for D>=2.
                D = r+1
                for a in (1,v-1):
                    if a==1:
                        lo = [0,*range(2,D)]
                        hi = {*range(D,v),v+1}
                    else:
                        lo = sorted(set(range(D))-{D-2})
                        hi = {D-2,*range(D,v)}
                    def shift(t,j):
                        return t+j if t+j in hi else None
                    letters = [u for u in range(1,v) if u!=a]
                    for i in range(1,h+1):
                        rank = wedge_rank(lo,letters,shift,i,p)
                        assert rank == min(r*C(h,i),s*C(h,i-1)), (p,v,r,a,i)
                        count += 1
    print(f'{count} edge matrices and {extended} restored maps in degrees r,r+1 through v=10 over F_2, F_3 and F_5.')


def subspaces():
    # Use coordinate subspaces of every codimension, then noncoordinate
    # hyperplanes. No multiplication table is changed to diagonal form.
    n = 0
    for v in range(3,8):
        for D in range(1,v+1):
            for d in range(1,v):
                k = v-1-d
                fam = [[[(j,1)] for j in subset] for subset in combinations(range(1,v),d)]
                if k>=1:
                    for c in [1,-1]:
                        fam.append([[(j,1),(v-1,c)] for j in range(1,d+1)])
                for L in fam:
                    for i in range(1,d+1):
                        if D-k<i<D:
                            continue
                        def vectors():
                            for a in range(D):
                                for w in combinations(range(d),i):
                                    out = {}
                                    for u,j in enumerate(w):
                                        for b,t in L[j]:
                                            if D<=a+b<v:
                                                out[a+b,w[:u]+w[u+1:]]=t*(-1)**u
                                    yield out
                        for p in (2,3,5):
                            rank=direct_rank(vectors(),p)
                            assert rank==(D*C(d,i) if D<=i else (v-D)*C(d,i-1))
                            n+=1
    print(f'{n} subspace rank checks through v=7 in the two guaranteed degree ranges.')


def minors():
    # Expand each determinant over Z by columns. Each key is a monomial
    # in independent indeterminates, stored as a sorted tuple of indices.
    from collections import defaultdict
    from functools import lru_cache
    @lru_cache(None)
    def det(rows,cols,s):
        if not rows:
            return {():1}
        poly = defaultdict(int)
        for j,c in enumerate(cols):
            i = rows[0]-c
            if 0<=i<=s:
                for m,u in det(rows[1:],cols[:j]+cols[j+1:],s).items():
                    poly[tuple(sorted((i,)+m))]+=(-1)**j*u
        return {m:u for m,u in poly.items() if u}
    n = 0
    for v in range(3,11):
        for r in range(1,v):
            s = v-r
            family = []
            for I in combinations(range(1,v),r):
                M = det(I,(0,*range(2,r+1)),s)
                total=defaultdict(int)
                for j in range(r):
                    J = I[:j]+(I[j]+1,)+I[j+1:]
                    for m,u in det(J,tuple(range(1,r+1)),s).items():
                        total[m]+=u
                assert M=={m:u for m,u in total.items() if u}
                family.append(M)
                n+=1
            for p in (2,3,5):
                # Reduce coefficients before elimination, allowing for repeated terms.
                image = [{m:u%p for m,u in f.items() if u%p} for f in family]
                assert direct_rank(image,p)==len(family)
            det.cache_clear()
    print(f'{n} integer minor identities through v=10, with polynomial independence over F_2, F_3 and F_5.')


def several():
    n = 0
    for h in range(3,101):
        g = F(h+7,4)
        gp = 1+F((h+2)*(h-1),4*h)
        s = max(3,(h+2)//2)
        assert gp<=g<=s
        assert 11-F(15,h) <= h+3+F(1,h)
        assert 3*gp-4 <= h
        assert 3*g-5+F(h-1,6)<=h
        for t in range(4,101):
            B = h*(t-2)+C(t,2)
            a = min(4,s)
            assert (2*gp-1)*t+gp*sum(range(t-a,0,-s))-2<=B
            if t >= 6:
                b = 4 if h<=7 else s
                rest = F(h-1,2) if h<=7 else F((h-1)*t,6)
                assert (2*g-1)*t+g*sum(range(t-b,0,-s))-2+rest <= B+2
            if t>=5 and h==3:
                Z0 = sum(range(t,0,-3))
                assert F(9,7)*(t+Z0)+Z0-F(10,7) <= B+2
            n += 1
    print(f'{n} scalar bounds for 3<=h<=100, 4<=t<=100.')


def small():
    count = 0
    for v in range(5,14):
        for h in range(1,v-2):
            t=v-h-1
            for Y in combinations(range(1,v),h):
                if gcd(v,*Y)>1:
                    continue
                Q,ell = words(v,Y)
                f=sum(n==2 for n,w in Q)
                N=len(Q)-h-1
                Z=sum(ell.values())+1-v
                b0=(1 not in Y)+(v-1 not in Y)
                u=sum(d==2 for d in ell.values())
                assert u<=f<=2*u and N+b0<=t+Z
                if t==2:
                    assert all(n<=3 for n,w in Q)
                    if v==6:
                        a=tuple(j for j in range(1,v) if j not in Y)
                        b=min(a,tuple(v-i for i in reversed(a)))
                        assert missing_rows(Y,Q)[1]=={(1,4):7,(2,3):8,(2,4):9}.get(b,3)
                    if h>=4 and b0:
                        assert f==N<=3
                if t>=3 and h==2:
                    sig=sum(all((n+1,w+x) not in Q for x in Y) for n,w in Q)
                    starts=sum(w<(n-2*j-1)*v for n,w in Q for j in range(1,n))
                    B=h*(t-2)+C(t,2)
                    if (v,Y)!=(6,(1,5)):
                        assert N+sig-2+min(starts,Z-2)<=B
                    if u==3:
                        assert 5*(sig-2)+2<=2*(v//2)
                if t>=3 and h>=3 and v<=10:
                    K=missing_rows(Y,Q)
                    B=h*(t-2)+C(t,2)
                    starts=sum(w<(n-2*j-1)*v for n,w in Q for j in range(1,n))
                    Rmax=min(starts,Z-2,Z-(f-u))
                    assert K[0]+Rmax+b0 <= B+2, (v,Y,K,Rmax,b0,B)
                count += 1
    print(f'{count} residue sets for the endpoint refinements through v=13.')


if __name__ == '__main__':
    loss()
    pencils()
    subspaces()
    minors()
    several()
    small()

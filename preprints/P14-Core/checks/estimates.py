"""Exact consistency checks for the inequalities used in NS-P14-Core.tex."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb as C

if __package__:
    from .koszul import frontier, profile, theta
else:
    from koszul import frontier, profile, theta


def multiplicity():
    for n in range(1,100):
        assert sum(Q(n,j)-Q(1,3) for j in range(4,3*n+1)) <= Q(n*n-1,6)
    for r in range(2,32):
        k = r-1
        a = C(r+1,2)
        for X in range(15):
            for Y in range(15):
                e, d, Z = r+1+X, a+Y, r-2
                B, V = e+d-1, e+Q(d-3,2)
                M = C(B,2)-C(e,2)
                U = d*V/3+Q(3*k-2,6)*d+Q(r+1,3)*(B-a)+Q(k*k-1,6)*B
                diff = 8*X*Y+2*Z*(Z+6)*X+4*Y**2+2*(Z**2+7*Z+11)*Y+2*Z**3+19*Z**2+39*Z+18
                assert 12*(M-U)==diff>0
        for j in range(1,r+1):
            for s in range(2,14):
                for t in range(20):
                    weight = Q(r-j,s+t+j-1)
                    if t>=2:
                        weight += Q(j-1,s+t+j-2)
                    assert weight <= Q(r-1,t+2)
    print('Multiplicity estimates: harmonic sums to 99, ranks and expansion to r=31.')


def omissions():
    for h in range(1,101):
        for i in range(1,h+1):
            for x in range(1,h):
                f = C(x,h-i)+C(h-x,h-i)
                assert f <= C(h,i-1)+(h==2 and i==1)
                assert i==h or f <= C(h,i)
        for t in range(2,165):
            v = h+1+t
            M = C(v,2)-C(h+2,2)
            B = M+1
            assert B==h*(t-1)+C(t+1,2)
            if h==1:
                assert v+C(v-3,2)-2<=M
            elif h==2:
                W = 1+v*v//4
                save = 2 if t<=3 else int(t<=5)
                assert 2*W-v+2-save<C(v,2)
                if v>=7:
                    W = 2*v-3+(v-5)**2//4
                    assert W<C(v-1,2) and 2*W-3-save<C(v,2)
                if v%2==0:
                    l = v//2
                    assert C(l+1,2)+(l+2)//2+l+1+(l-1)**2-save<C(v,2)
            elif t<=h:
                if t==2:
                    assert M>=5
                else:
                    assert t+Q(2*t*(h+2),3)-2*(t==3)<B
            else:
                s = Q(h+1,2) if h>=5 else Q(3)
                z = t*t/(2*s)+Q(t,2)+s/8
                margin = B-z-(h+3)*(t+z)/4-Q((h-1)*t,6)
                assert margin==t*t*(4*s-h-7)/(8*s)+Q((11*h-23)*t,24)-h-(h+7)*s/32
                assert margin>0 or (h==3 and t==4 and margin==Q(-15,16))
                if h==3 and v%2==0:
                    l = v//2
                    assert B-((l-2)*(l-1)+Q(3,2)*(C(l+1,2)-3)+Q(1,2))==Q(l*l+5*l-28,4)>0
    print('Endpoint inequalities: h=1..100, t=2..164 and interior block sizes.')


def direct_rank(cols,p):
    piv = {}
    for x in cols:
        while x:
            b = max(x)
            if b not in piv:
                c = pow(x[b],-1,p)
                piv[b] = [(i,a*c%p) for i,a in x.items()]
                break
            c = x[b]
            for i,a in piv[b]:
                val = (x.get(i,0)-a*c)%p
                if val:
                    x[i] = val
                else:
                    x.pop(i,None)
    return len(piv)


def matrices():
    # Direct signed exterior differentials, without changing the basis.
    count = 0
    for v in range(2,10):
        for D in range(1,v+1):
            for omit in [0,*range(2,v-1)]:
                letters = [x for x in range(1,v) if x!=omit]
                h = len(letters)
                def columns():
                    for s in range(D):
                        for w in combinations(letters,i):
                            yield {(s+x,w[:j]+w[j+1:]):(-1)**j
                                   for j,x in enumerate(w) if D<=s+x<v}
                for i in range(1,h+1):
                    for p in [2,3,5]:
                        r = direct_rank(columns(),p)
                        assert r == min(D*C(h,i),(v-D)*C(h,i-1))
                        if D<v:
                            assert r >= C(h,i if D<=i else i-1)
                        count += 1
    print(f'{count} signed arithmetic and interior-deletion differentials over F_2, F_3 and F_5.')


def minima():
    for v in range(2,71):
        rows = frontier(v)
        for d in range(1,v+1):
            gap = profile(v,d)
            for i,a in enumerate(gap,1):
                assert theta(v+1,i)-theta(v,i)-a==min(d*C(v-1,i),(v-d)*C(v-1,i-1))
            assert any(all(x<=y for x,y in zip(row,gap)) for row in rows)
            if d<v:
                for i,(x,y) in enumerate(zip(gap,profile(v,d+1)),1):
                    assert y-x==(i<=d)*C(v,i)-C(v-1,i)
        betti = [tuple(x+y for x,y in zip((0,)+r,r+(0,))) for r in rows]
        assert list(map(min,zip(*rows)))==[C(v-2,i) for i in range(v-1)]
        assert list(map(min,zip(*betti)))==[min(C(v,i),C(v,i-1)) for i in range(1,v+1)]
        assert min(map(sum,betti))==v*C(v-1,(v-1)//2)
        for x in list(zip(*rows))+list(zip(*betti))+[list(map(sum,betti))]:
            k = x.index(min(x))
            assert list(x)==sorted(x[:k],reverse=True)+sorted(x[k:])
    assert [[x[1]<=4,x[2]<=2,2*x[0]+x[2]<=5] for x in frontier(4)]==[
        [True,False,True],[True,True,False],[False,True,True]]
    print('Minimal gaps, quantile differences and interval tests through v=70.')


if __name__ == '__main__':
    multiplicity()
    omissions()
    matrices()
    minima()

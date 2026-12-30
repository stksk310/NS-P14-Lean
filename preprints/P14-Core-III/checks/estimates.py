"""Exact consistency checks for the inequalities used in NS-P14-Core.tex."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb as C

if __package__:
    from .koszul import frontier, profile, theta
else:
    from koszul import frontier, profile, theta


def multiplicity():
    s=Q(0)
    for j in range(4,301):
        assert 2*s+Q(1,j)<=Q(2*j,9)
        prev=s
        s+=Q(1,j)
        assert 9*s*s<=2*(j-3)-1
        if j==9:
            assert prev==Q(743,840)<Q(1,4)+Q(2,5)+Q(2,7)
        assert (Q(1,j)+Q(1,j+1)>Q(2,9))==(j<9)
    for n in range(1,100):
        assert sum(Q(n,j)-Q(1,3) for j in range(4,3*n+1)) <= Q(n*n-1,6)
    for r in range(2,32):
        k = r-1
        a = C(r+1,2)
        for X in range(15):
            for Y in range(15):
                e, d = r+1+X, a+Y
                B, V = e+d-1, e+Q(d-3,2)
                M = C(B,2)-C(e,2)
                U = d*V/3+Q(3*k-2,6)*d+Q(r+1,3)*(B-a)+Q(k*k-1,6)*B
                diff = 2*e*(r-2)*(r+4)+r*r-r+16+2*(d-a)*(2*d+4*e-2*r-3)
                assert 12*(M-U)==diff>0
        for j in range(1,r+1):
            for s in range(2,14):
                for t in range(20):
                    weight = Q(r-j,s+t+j-1)
                    if t>=2:
                        weight += Q(j-1,s+t+j-2)
                    assert weight <= Q(r-1,t+2)
    print('Multiplicity estimates: square estimate to j=300, tail to p=99, ranks and expansion to r=31.')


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
            assert M == (t-1)*(h+1+Q(t,2))
            if h==1:
                assert M==t+C(t+1,2)-2
            if h in (2,3):
                z = (t+1)**2//4
                assert z == sum(range(t,0,-2))
                assert t+2*z-2+t//2+h-3 == M-(h-2)*(t-2) <= M
            if h<3:
                continue
            g = Q(h+7,4)
            if t==2:
                assert M>=5
                continue
            s = max(3,(h+2)//2)
            F = (t-3)*(Q(h-1,3)+Q(t,2))
            tail = sum(range(t-s,0,-s))
            z = t+tail
            B = z-2+Q(h+3,4)*(t+z)+Q(h-1,12)*2*t
            assert g<=s and g*(t//s)<=g+t-3<t+Q(h-4,3)
            assert M-B==F-g*tail>=0
    print('Residue bounds and increments for h=1..100, t=2..164. One-omission blocks for h=1..100.')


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

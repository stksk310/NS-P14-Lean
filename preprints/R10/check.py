"""Small independent checks of the compression inequalities and constants.
Uses GF(2) in the original homogeneous presentation and the endpoint table.
No third-party packages. This script is not part of the proof."""
from collections import defaultdict
from itertools import combinations
from math import comb, erf, exp, pi, sqrt

def rank(letters, i, allowed=None):
    # For fixed total offset a row is determined by the exterior monomial.
    basis = defaultdict(dict)
    wedges = {sum(1 << x for x in F): k
              for k, F in enumerate(combinations(letters, i))}
    result = 0
    for F in combinations(letters, i+1):
        mask = sum(1 << x for x in F)
        total = sum(F)
        rows = [(x, 1 << wedges[mask ^ (1 << x)]) for x in F]
        for y in letters:
            v = sum(row for x, row in rows
                    if allowed is None or x+y in allowed)
            pivots = basis[total+y]
            while v:
                p = v.bit_length()
                if p not in pivots:
                    pivots[p] = v
                    result += 1
                    break
                v ^= pivots[p]
    return result

def test(L, H):
    t = len(H)
    I = sorted(set(range(L+1)).difference(H))
    if len({a+b for a in I for b in I}) < 2*L+1:
        return 0
    h = L-t-1
    V = I[1:-1]
    labels = set(H) | {L+a for a in H}
    assert labels == {x+y for x in V for y in V if x+y in labels}
    projections = []
    for U in (V[::2], V[:h//2], V[1::2]):
        internal = {q for q in labels
                    if all(a in U and b in U for a in V for b in V if a+b==q)}
        small = [len(internal)*comb(len(U),a)-rank(U,a,internal)
                 for a in range(len(U)+1)]
        assert not small[0]
        projections.append((len(U),small))
    old = 0
    for i in range(1,h+1):
        C = comb(h,i)
        N = comb(h,i-1)
        strand = ((h+2)*comb(h+2,i+1)-comb(h+2,i+2)-rank(I,i))
        E = 2*t*C-(i+1)*comb(h+1,i+2)+strand
        K = 2*t*C-rank(V,i,labels)
        assert K-2*t*N <= E <= K
        assert K*N >= old*C
        old = K
        for u,small in projections:
            projected = sum(v*comb(h-u,i-a) for a,v in enumerate(small) if a<=i)
            assert projected <= K and projected-2*t*N<=E
        assert E <= (2*t-min(t,h-i))*C
    return h

def tail_table():
    ends = [0,1,2,5,8,11,14,19,24,31]
    d = [next(i for i,v in enumerate(ends) if v>=e) for e in range(32)]
    assert all(d[a]+d[b]>=d[a+b] for a in range(32) for b in range(32-a))
    print("two-end inequalities",sum(range(1,33)))
    for t in range(4,32):
        j = t+d[t]+1
        h = max(t*(t+1)-1,(d[t]+1)*j)
        assert h+2>t*(t+1) and h+1>(d[t]+1)*j
        assert j<=2*t and (j-t)*(h-j+1)>d[t]*(h+1)
    left,right=0.,2.
    for _ in range(80):
        a=(left+right)/2
        if a*(1+erf(a))/2+exp(-a*a)/(2*sqrt(pi)) < sqrt(2):
            left=a
        else:
            right=a
    print("2a(1/2) approximate",format(2*left,".9f"))

def masses():
    def decreasing(cap,remaining,seq):
        yield seq
        for a in range(1,min(cap,remaining)+1):
            yield from decreasing(a-1,remaining-a,seq+[a])
    count=0
    for seq in decreasing(45,45,[]):
        mass=sum(seq)
        for m in range(1,len(seq)+1):
            # 2 * initial mass + m^2 >= 2*m*sqrt(2*mass)
            assert (2*sum(seq[:m])+m*m)**2 >= 8*m*m*mass
        count+=1
    print("decreasing mass profiles",count)

if __name__ == "__main__":
    masses()
    tail_table()
    total = counts = 0
    for t,upper in [(1,10),(2,11),(3,12)]:
        for L in range(3*t+2,upper+1):
            for H in combinations(range(2,L-1),t):
                n = test(L,H)
                total += n
                counts += int(n>0)
    print("GF(2) lists", counts, "ranks", total)


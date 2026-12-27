"""Independent checks for NS-P14 R11. Only the Python standard library is used.
The proofs of the limit statements do not rely on the following tests.
The exhaustive rank certificate for the threshold uses endpoints.cpp.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb, sqrt
from pathlib import Path


def sums(A):
    return {a+b for a, b in combinations_with_replacement(A, 2)}


def stamp_tests():
    caps = [0, 1, 2, 5, 8, 11, 14, 19, 24, 31, 36, 43]
    seen = []
    for row in Path(__file__).with_name('endpoints.txt').read_text().splitlines():
        fields = row.split()
        if fields[0] != 'd':
            continue
        d, e = int(fields[1]), int(fields[3])
        A = list(map(int, fields[5:]))
        assert A == sorted(set(A)) and A[0] == 0 and len(A) == 1+d
        assert e == caps[d] and max(A) <= e+d
        assert not set(range(e+d+1))-sums(A)
        seen.append(e)
    assert seen == caps[1:]
    N = caps[-1]+1
    d = [next(i for i, n in enumerate(caps) if n >= e) for e in range(N)]
    assert all(d[i+j] <= d[i]+d[j] for i in range(N) for j in range(N-i))
    for t in range(4,N):
        j = t+d[t]+1
        h = max(t*(t+1)-1, (d[t]+1)*j)
        assert j <= 2*t and (j-t)*(h+1-j) > d[t]*(h+1)
    print('bases checked', len(seen), 'splits checked', N*(N+1)//2)
    for r in range(2,121):
        m = r*r
        A = {s+i*b for b, off in [(1,(0,3*m)),(r,(0,m,2*m)),(r+1,(6*m,10*m))]
             for s in off for i in range(r+int(b==1))}
        assert len(A) <= 7*r+2
        mask = sum(1<<a for a in A)
        out = 0
        for a in A:
            out |= mask << a
        assert out & ((1<<(14*m))-1) == (1<<(14*m))-1
    print('seven blocks checked for r = 2 through 120')


def compression():
    count = shorter = 0
    for m in range(2,18):
        for mask in range(1<<(m-2)):
            A = {0,1} | {j for j in range(2,m) if mask>>(j-2)&1}
            H = set(range(m+1)) - A
            if H - sums(A):
                continue
            keep = {0} | {a for a in A if any(h-a in A for h in H)}
            new = {j for j, a in enumerate(sorted(keep|H)) if a in keep}
            assert not set(range(len(keep)+len(H))) - sums(new)
            assert m <= 2*len(H)+len(keep)-1
            count += 1
            shorter += int(len(keep)<len(A))
    print('covered prefixes', count, 'nontrivial compressions', shorter)


def gf2_rank(V, H, a):
    # Each column has fixed total weight. Within one weight the output wedge
    # determines the sum label. XOR performs elimination over GF(2).
    basis = defaultdict(dict)
    index = {F:i for i,F in enumerate(combinations(V,a))}
    for F in combinations(V,a+1):
        rows = [(x,1<<index[F[:j]+F[j+1:]]) for j,x in enumerate(F)]
        for v in V:
            column = sum(row for x, row in rows if v+x in H)
            pivots = basis[sum(F)+v]
            while column:
                p = column.bit_length()
                if p not in pivots:
                    pivots[p] = column
                    break
                column ^= pivots[p]
    return sum(map(len,basis.values()))


def exteriors():
    tests = ranks = 0
    for m in range(2,12):
        for mask in range(1<<(m-2)):
            V = [1]+[a for a in range(2,m) if mask>>(a-2)&1]
            H = set(range(1,m+1))-set(V)
            if H-sums(V):
                continue
            n = len(V)
            r = [gf2_rank(V,H,a) for a in range(n+1)]
            k = [len(H)-F(v,comb(n,a)) for a,v in enumerate(r)]
            w = [F(0)]+[F(r[a],comb(n,a+1)) for a in range(n)]
            assert k[0] == 0 and k[-1] == len(H)
            assert sorted(k)==k and sorted(w)==w
            for p in [F(1,4), F(1,2), F(4,5)]:
                def mean(seq):
                    return sum(y*comb(n,a)*p**a*(1-p)**(n-a)
                               for a,y in enumerate(seq))
                assert mean(w)==p*(len(H)-mean(k))/(1-p)
            # Filling the last hole removes exactly one output basis element.
            r0 = [gf2_rank(V,H-{m},a) for a in range(n+1)]
            assert all(0 <= x-y <= comb(n,a)
                       for a,(x,y) in enumerate(zip(r,r0)))
            tests += 1
            ranks += 2*(n+1)
    print('GF(2) prefix tables', tests, 'contraction ranks', ranks)


def packing(r, a, k):
    m, b = r*(r-1), r*a
    offsets = [0]+[2*b+i*(m+b) for i in range(k-1)]
    q = 2*b+(k-1)*(b+m)
    X = [j+x for j in offsets for x in range(r)]
    Y = [r*u for u in range(a)]
    Z = [b+(r-1)*c for c in range(r)]
    A = sorted(set(X+Y+Z))
    reps = Counter(i+j for i,j in combinations_with_replacement(A,2))
    assert all(reps[v] for v in range(q))
    assert len(A)==(k+1)*r+a-1 and max(A)<q
    collision = sums(X)|sums(Y)|sums(Z)
    rigid = candidate = 0
    for j,w in enumerate(offsets):
        for x in range(1,r-1):
            for c in range(1,r-1):
                for u in range(1,a):
                    i1, i2, i3 = w+x, r*u, b+c*(r-1)
                    pairs = (i1+i2,i1+i3,i2+i3)
                    predicted = (r-c <= u <= a-c and (j!=0 or x>c)
                                 and (j!=1 or u>=r-1-x))
                    candidate += int(predicted)
                    if any(y in collision for y in pairs):
                        continue
                    actual = all(y<q and reps[y]==1 for y in pairs)
                    assert predicted==actual, (r,a,k,j,x,c,u,pairs,actual)
                    rigid += int(actual)
    region = (r-2)**2*(a-r+1)
    loss = sum(min(max(c-x-1,0),a-r+1)
               for x in range(1,r-1) for c in range(1,r-1))
    assert candidate == (comb(r-2,2)*(a-r+1)+(k-1)*region
                         - int(k>=2)*loss)
    return candidate, rigid


def example():
    H = [2,5,6,7,8,10,14,15,17,18]
    bounds = []
    for t in range(len(H)+1):
        gaps = set(H[:t])
        A = set(range(max(gaps|{0})+1))-gaps
        assert not gaps-sums(A)
        active = sum(any(h-a in A for h in gaps) for a in A-{0})
        bounds.append(active+len(H)-t)
    assert min(bounds)==bounds[-1]==8
    mat = [[int(a-b in {1,3,4}) for b in sorted(A-{0,16})]
           for a in H if a not in {7,8,18}]
    def determinant(M):
        if not M:
            return 1
        return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in M[1:]])
                   for j,x in enumerate(M[0]) if x)
    assert abs(determinant(mat))==1
    print('ten-hole example, activity', bounds[-1], 'minor',determinant(mat))


def terminal():
    # Independent check before any linear section. Use total weights in
    # the full homogeneous Koszul matrix as in R10, Section 2.1.
    examples = [(12,[2,5,6]), (13,[4,5,6]), (14,[2,5,6,7]), (15,[2,5,6,7]),
                (17,[2,5,6,7,8]), (20,[2,4,7,8,9,10,11]), (19,[2,4,7,8,9,10])]
    lists = ranks = estimates = losses = 0
    for L,H in examples:
        I = sorted(set(range(L+1))-set(H))
        assert sums(I)==set(range(2*L+1))
        h, t = len(I)-2,len(H)
        A = [i for i in I if i < max(H)]
        a = sum(any(m-b in A for m in H) for b in A if b)
        run = L-max(H)
        assert run >= t+1
        m = next(j for j in range(1,a+1) if j*a-comb(j,2)>=t)
        rt = next(j for j in range(1,a+1) if comb(j+1,2)>=t)
        for j in range(h):
            i = h-j
            C = comb(h,i)
            strand = ((h+2)*comb(h+2,i+1)-comb(h+2,i+2)
                      - gf2_rank(I,set(range(2*L+1)),i))
            E = 2*t*C-(i+1)*comb(h+1,i+2)+strand
            rank = 2*t*C-E
            assert rank <= min(j,t+a)*comb(h+1,j)
            for k in range(1,min(j,t+a)+1):
                q = 1+max(0,k-t-rt)
                if run>=t+q:
                    assert rank*h >= C*(k*h-j*comb(q,2))
                    estimates += 1
            if 1<=j<=m:
                assert rank == j*comb(h+1,j)-comb(h+1,j-1)
                losses += 1
            ranks += 1
        lists += 1
    print('GF(2) full lists',lists,'ranks',ranks,'ordered bounds',estimates,
          'terminal equalities',losses)


def constants():
    assert (F(18,7)*F(895,1000)*(F(895,1000)+F(5,6))**2
            *(F(4,3)-F(893,1000)))<F(64,21)
    assert sum([F(73,42),F(19,28),F(3,14),F(9,28)])==F(62,21)
    eta = F(65,10**7)
    E = F(7,10**6)
    assert 2*E+6*E/(F(7,1000)-4*E) < F(62,10000)
    assert eta <= E*(1-eta-F(1,10000))
    assert F(36,35)*(2-4*F(71,10000))*(1-eta-F(1,10000)) > F(1423,1000)**2
    y = F(45,10**7)
    assert F(1423,1000)*y<eta and F(14,30)*F(14,10)*F(8,1000)*y>F(2,10**8)
    def square(k):
        return F((2*k-1)**3,9*(k+1)**2*(12*k*k-5*k+1))
    assert square(3)==F(47,6)**2*F(5,94)**3 > square(2) > F(1,216)
    assert all(square(k+1)<square(k) for k in range(3,1000))
    print('packing optimum %.12f, large-x floor %.12f' %
          (sqrt(square(3)),6*sqrt(2/35)))
    print('rounding upper error in the limit %.12f' % (sqrt(3.5)-sqrt(2))**2)


if __name__=='__main__':
    stamp_tests()
    example()
    constants()
    compression()
    exteriors()
    terminal()
    runs = 0
    for r in (4,5,7,11,17):
        for a in (r-1, r, 3*(r-1)//2, 2*(r-1), 21*(r-1)//5):
            for k in range(1,6):
                packing(r,a,k)
                runs += 1
    print('packing parameters tested',runs)
    for r in (16,32,48,64):
        print('r',r,'candidates and rigid triples after exclusions',
              *packing(r,21*(r-1)//5,3))


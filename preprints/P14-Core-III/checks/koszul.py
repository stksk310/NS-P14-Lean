"""Direct Koszul chains over F_2, using only Python's standard library.

The cone computation does not use any progression formula or gap estimate.
The local computation first divides by the regular multiplicity variable.
All wedge bases are increasing tuples of numerical generators. Matrices have
binary columns stored as integers. Tor here is homology of Koszul chains.
"""
from collections import Counter
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations
from math import comb, gcd, inf


def atoms(gs):
    a = sorted(set(gs))
    attainable = {0}
    keep = []
    for x in a:
        if x in attainable:
            continue
        keep.append(x)
        for j in range(x, max(a)+1):
            if j-x in attainable:
                attainable.add(j)
    return tuple(keep)


@lru_cache(256)
def model(g):
    m = g[0]
    # Minimum offset cost in each residue, then shortest attaining word.
    best = [(inf, inf)]*m
    best[0] = (0, 0)
    pq = [(0, 0, 0)]
    while pq:
        a, n, r = heappop(pq)
        if (a, n) != best[r]:
            continue
        for y in g[1:]:
            z = (r+y) % m
            pair = a+y-m, n+1
            if pair < best[z]:
                best[z] = pair
                heappush(pq, (*pair, z))
    # At and above stop[r], the least offset realizes the largest order.
    stop = [a+n*m for a, n in best]
    bound = max(stop)+m
    order = {0: 0}
    for x in range(1, bound+1):
        l = max((order[x-y]+1 for y in g if x-y in order), default=-1)
        if l >= 0:
            order[x] = l
    for x in range(bound+1):
        if x >= stop[x % m]:
            assert order[x] == (x-best[x % m][0])//m
    ap = tuple(x for x in order if x-m not in order)
    assert len(ap) == m
    terminal = [x for x in order if x < stop[x % m] and order[x+m] > order[x]+1]
    # The x-homology lives on the Apery representatives, jump targets,
    # and jump sources (one exterior letter). Remaining wedges add <= e-1.
    cutoff = max(order[x] for x in (*ap, *(y+m for y in terminal)))+len(g)-1
    def degree(x):
        if x >= stop[x % m]:
            return (x-best[x % m][0])//m
        return order.get(x, -1)
    return ap, degree, cutoff, bool(terminal)


@lru_cache(1024)
def exterior(g, j):
    return tuple(combinations(g, j))


def basis(g, n, i):
    ap, degree, _, _ = model(g)
    if n is None:
        base, letters = ap, g[1:]
    else:
        if n < i:
            return {}
        base = tuple(x for x in range(g[0]*(n-i), g[-1]*(n-i)+1) if degree(x) == n-i)
        letters = g
    return {(x, w): t for t, (x, w) in enumerate((x, w) for w in exterior(letters, i) for x in base)}


def differential(src, dst):
    for x, w in src:
        col = 0
        for j, y in enumerate(w):
            pos = dst.get((x+y, w[:j]+w[j+1:]))
            if pos is not None:
                col ^= 1 << pos
        yield col


def rank(cols):
    piv = {}
    for a in cols:
        while a:
            b = a.bit_length()
            if b in piv:
                a ^= piv[b]
            else:
                piv[b] = a
                break
    return len(piv)


@lru_cache(1024)
def betti(g, local=False):
    out = [0]*(len(g)+1)
    for n in ([None] if local else range(model(g)[2]+1)):
        prev = {}
        for i in range(len(out)):
            cur = basis(g, n, i)
            r = rank(differential(cur, prev))
            out[i] += len(cur)-r
            if i:
                out[i-1] -= r
            prev = cur
    assert min(out) >= 0 and out[0] == 1
    return tuple(out)


def map_rank(g, G, i, local):
    # Rank on homology equals rank of [[d_S,0],[f,d_T]] minus
    # ranks of the two differentials. Compute in each internal degree.
    ans = 0
    choices = {}
    for y in g[1:]:
        choices[y] = next((z for z in G if model(G)[1](y-z) >= 0), None) if y not in G else y
        assert choices[y] is not None
    for n in ([None] if local else range(model(g)[2]+1)):
        src = basis(g, n, i)
        if not src:
            continue
        prev, dst = basis(g, n, i-1), basis(G, n, i)
        ds = list(differential(src, prev))
        dt = list(differential(basis(G, n, i+1), dst))
        total = [col << len(prev) for col in dt]
        for (x,w), d in zip(src, ds):
            if local:
                q = tuple(sorted(choices[y] for y in w))
                x += sum(w)-sum(q)
            else:
                q = w
            pos = dst.get((x,q))
            total.append(d if pos is None else d | (1 << (len(prev)+pos)))
        ans += rank(total)-rank(ds)-rank(dt)
    return ans


def ranks(g, local):
    row = []
    for b in betti(g, local):
        row.append(b-(row[-1] if row else 0))
    assert row[-1] == 0 and min(row) >= 0
    return row


def theta(n,i):
    return n*comb(n-2,i)-comb(n-1,i+1)


def profile(v,d):
    return tuple(comb(v-2,i-1)+max(0,d-i)*comb(v-1,i-1)+max(0,i-d)*comb(v-1,i)
                 for i in range(1,v))


def frontier(v):
    if v == 4:
        return [(1,4,3),(2,2,2),(2,5,1)]
    return [profile(v,d) for d in range(1,v)]


stats = Counter()
seen = set()


def check(g, G, check_maps=True):
    if (g,G) in seen:
        return
    seen.add((g,G))
    assert g == atoms(g) and G == atoms(G)
    m = g[0]
    e, v = len(g), len(G)-1
    assert m == G[0] and e <= v+1 and gcd(*g) == 1 and not model(G)[3]
    tr = ranks(G,False)
    assert ranks(G,True) == tr
    D = v-(m-1)%v
    assert tuple(tr[i]-theta(v,i) for i in range(1,v)) == profile(v,D)
    cr, lr = ranks(g,False), ranks(g,True)
    assert all(c >= l for c,l in zip(cr,lr))
    if e == v+1:
        assert lr == cr == tr
    else:
        for row in (lr,cr):
            delta = tuple(tr[i]-(row[i] if i < len(row) else 0) for i in range(1,v))
            assert any(all(a >= b for a,b in zip(delta,p)) for p in frontier(v)), (g,G,delta)
            if v>=4 and g[-1]==G[-1] and all(a in G for a in g):
                from .endpoints import profiles
                pool=profiles(v)
                assert any(all(a>=b for a,b in zip(delta,p)) for p in pool.values()), (g,G,delta)
                stats['endpoint list comparisons by ring'] += 1
                if m>v+1 and e==v and v>=5:
                    a=next(j for j,u in enumerate(G) if u not in g)
                    if 2<=a<=v-2:
                        d = min(v-1,max(2,D))
                        U = profile(v,d)
                        assert all(x>=y+(v-4)*(i==min(d,v-2)) for i,(x,y) in enumerate(zip(delta,U),1))
                        assert all(delta[i-1]>=comb(v-2,i-1)+v-4 for i in range(1,v-1))
                        assert all(delta[i-1]+(delta[i-2] if i>1 else 0)>=min(comb(v,i-1),comb(v,i))+v-4 for i in range(1,v))
                        stats['strict interior comparisons by ring'] += 1
            if e < v:
                M = comb(v,2)-comb(e,2)
                for i,x in enumerate(row[1:],1):
                    assert x <= theta(e,i)+M*comb(e-2,i-1) <= theta(v,i), (g,G,i,x)
                stats['pairs of ring and comparison satisfying (1.1)'] += 1
            excess = [i for i,x in enumerate(row[1:],1) if x > theta(v,i)+comb(v-2,i-1)]
            exceptional = v == 4 and m >= 9 and m%4 == 1 and g == (m,G[1],G[3],G[4])
            assert excess == ([1] if exceptional else []), (g,G,excess)
        stats['proper embedding-dimension drop'] += 1
    if g != G and check_maps:
        for local in [True,False]:
            i = max(j for j,b in enumerate(betti(g,local)) if b)
            k = map_rank(g,G,i,local)
            assert i == (e-1 if local or not model(g)[3] else e)
            assert 0 <= k < betti(g,local)[i], (g,G,i,k)
            if i == e:
                assert k == 0
            stats['top maps with nonzero kernel'] += 1
            stats['top maps with nonzero image'] += int(k > 0)
        stats['proper inclusions at equal embedding dimension'] += int(e == v+1)
    stats['distinct comparisons'] += 1
    stats['nonregular source cones'] += int(model(g)[3])


def run():
    # All subsets with the multiplicity retained, including absent right ends.
    for v in range(2,8):
        for m in range(v+1, 2*v+4):
            for b in (1,2):
                if gcd(m,b) != 1:
                    continue
                G = tuple(m+i*b for i in range(v+1))
                for r in range(1,v+1):
                    for pick in combinations(G[1:],r):
                        g = (m,)+pick
                        if gcd(*g) == 1:
                            check(g,G)
    # Irregular orders, redundant terms, and equal-size minimal presentations.
    for m in range(3,9):
        for r in range(1, min(4,m-1)+1):
            for pick in combinations(range(m+1,2*m+4),r):
                g = (m,)+pick
                if gcd(*g) == 1 and g == atoms(g):
                    check(g,atoms(range(m,g[-1]+1)))
    for v in range(2,8):
        for d in range(1,v):
            m = 1+(v-1)*(v+d)
            G = tuple(range(m,m+v+1))
            g = G[:-1]
            check(g,G)
            for local in (True,False):
                delta = tuple(x-y for x,y in zip(ranks(G,local)[1:v],ranks(g,local)[1:v]))
                assert delta == profile(v,d)
            stats['arithmetic witnesses'] += 1
    for m,d in ((12,1),(11,2),(10,3),(9,4)):
        G = tuple(range(m,m+5))
        g = (m,m+1,m+3,m+4)
        check(g,G)
        assert tuple(c-theta(4,i) for i,c in enumerate(ranks(g,False)[1:],1) if i<4) == {
            1:(0,1,0),2:(0,0,0),3:(1,0,0),4:(2,2,0)}[d]
        if m == 9:
            assert map_rank(g,G,1,False)<betti(g)[1]
        print(g, 'cone Betti', betti(g), 'target', betti(G), 'first map rank', map_rank(g,G,1,False))
    print('Direct Koszul chains over F_2')
    for key in sorted(stats):
        print(f'{key} = {stats[key]}')


if __name__ == '__main__':
    run()

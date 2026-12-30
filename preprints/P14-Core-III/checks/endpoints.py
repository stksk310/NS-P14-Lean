"""Checks of the two lists in the proof appendix and the short Helly tests.
The optional larger lengths test the displayed symbolic identities.
Only the standard library is required. The rows need not be pruned.
"""
from itertools import combinations
from math import comb


def C(n, i):
    return comb(n, i) if 0 <= i <= n else 0


def profiles(v):
    q = v-2
    def gap(d, i, edge):
        a, b = C(q,i), C(q,i-1)
        u = b+max(d-i,0)*C(q+1,i-1)+max(i-d,0)*C(q+1,i)
        t = d-int(edge)
        return u+min(t*a,(v-t)*b)-((i==q) if edge else q*(i==q-1)+2*(i==q))
    rows = {(k,d):tuple(gap(d,i,k=='J') for i in range(1,v))
            for k,ds in [('I',range(1,v)), ('J',range(2,q-1))] for d in ds}
    if v == 5:
        rows.update({('X',1):(3,14,15,4), ('X',2):(4,9,11,3)})
    return rows


def features(vec, kind):
    betti = tuple(x+y for x,y in zip((0,)+vec, vec+(0,)))
    return {'rank':vec, 'Betti':betti, 'mixed':vec+betti+(sum(betti),)}[kind]


def intersection(masks, universe):
    val = universe
    for mask in masks:
        val &= mask
    return val


def finite(v, kind):
    rows = list(profiles(v).values())
    universe = (1 << len(rows))-1
    masks = set()
    for x in zip(*(features(row,kind) for row in rows)):
        for a in set(x):
            masks.add(sum(1 << i for i,b in enumerate(x) if b <= a))
    masks.discard(universe)
    counts = []
    # For v=5 even the six-point bound suffices. Else use the two intervals.
    for size in range(2, (6 if v == 5 else 4)+1):
        n = 0
        for family in combinations(sorted(masks),size):
            if intersection(family,universe):
                continue
            if all(intersection(family[:i]+family[i+1:],universe) for i in range(size)):
                n += 1
        counts.append(n)
    return len(masks), tuple(counts)


def test_larger(v):
    q = v-2
    rows = profiles(v)
    for k in ('I','J'):
        vals = [features(row, 'mixed') for (label,d),row in rows.items() if label == k]
        for x in zip(*vals):
            assert list(x) == sorted(x[:x.index(min(x))],reverse=True)+sorted(x[x.index(min(x)):])
        for d in range(1 if k == 'I' else 2, v-1 if k == 'I' else q-2):
            inc = [y-x for x,y in zip(rows[k,d], rows[k,d+1])]
            for i,t in enumerate(inc,1):
                b = -C(q,i-1) if d<i else C(q+1,i-1) if d==i else C(q,i-2)
                if k == 'J':
                    b += (i==d)*C(q,d)+(i==d-1)*C(q,d-2)
                assert b == t
            assert sum(inc) == 2*sum(C(q,j) for j in range(d))-2**q+(k=='J')*(C(q,d)+C(q,d-2))
    for kind in ('rank','Betti'):
        if v < (10 if kind=='rank' else 9):
            continue
        vec = {k:features(row,kind) for k,row in rows.items()}
        a = 1 if kind == 'rank' else 2
        mid = vec['I',3]
        def accepts(w):
            return [w[0]<=v,w[a]<=mid[a],w[3]<=mid[3]-1,w[-1]<=v-3]
        assert not any(all(accepts(w)) for w in vec.values())
        for j,pos in enumerate([('J',3),('I',4),('I',3),('J',2)]):
            assert accepts(vec[pos]) == [k!=j for k in range(4)]


def short(v,kind):
    rows = {k:features(p,kind) for k,p in profiles(v).items()}
    I = lambda d: ('I',d)
    J = lambda d: ('J',d)
    X = lambda d: ('X',d)
    def between(a,b,c):
        assert all(x<=max(y,z) for x,y,z in zip(rows[a],rows[b],rows[c])), (v,kind,a,b,c)
    if v==5:
        for d in range(1,5):
            between(X(2),X(1),I(d))
    if v>=6:
        assert all(w<=x for w,x in zip(rows[J(2)],rows[I(2)]))
        rows.pop(I(2))
        if v<=8 or kind=='rank':
            for r in range(1,v):
                if r==2: continue
                for c in range(2,v-3):
                    if r<=c:
                        for d in range(c+1,v-3):
                            between(J(c),I(r),J(d))
                    else:
                        for k in range(r+1,v):
                            between(I(r),J(c),I(k))
    if v==6 or (v==7 and kind=='rank'):
        path=[I(1),J(2),*(I(i) for i in range(3,v))]
        for a,b,c in combinations(path,3): between(b,a,c)
        if v==7:
            for a in path:
                between(I(3),J(3),a)
    if kind=='mixed':
        return
    x=kind=='rank'
    fst=min(row[0] for row in rows.values())
    last=min(row[-1] for row in rows.values())
    assert not any(row[0]==fst and row[-1]==last for row in rows.values())
    if v==5:
        bounds=[(1,4),(3,10 if x else 19),(4 if x else 5,3)]
        witnesses=[I(2),X(2),I(1)]
    elif not x and v in (7,8):
        bounds=[(1,7),(3,61),(4,75)] if v==7 else [(1,8),(3,98),(5,154)]
        witnesses=[J(3),I(v-4),J(2)]
    elif x and v in (8,9):
        bounds=[(1,v),(2,rows[I(3)][1]),(4,rows[I(3)][3]-1)]
        witnesses=[J(3),I(4),J(2)]
    else:
        return
    def fails(row):
        return [i for i,(k,b) in enumerate(bounds) if row[k-1]>b]
    assert all(fails(row) for row in rows.values())
    assert all(fails(rows[w])==[i] for i,w in enumerate(witnesses))


if __name__ == '__main__':
    for v in range(4,10):
        for k,expected in zip(('rank','Betti','mixed'),((2,2,2),(3,3,3),(2,2,2),(2,3,3),(3,3,3),(3,4,4))[v-4]):
            short(v,k)
            counts=finite(v,k)
            assert max(j for j,n in enumerate(counts[1],2) if n)==expected
            print(v,k,counts)
    print('Witness comparisons and paths agree with the separate subset enumeration.')
    for v in range(6,81):
        test_larger(v)
    print('Differences, interval tests and sharp witnesses checked through v=80.')

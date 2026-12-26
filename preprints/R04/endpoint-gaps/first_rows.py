"""Finite check used only for the first two Betti numbers in the note.
Python 3.9 or later. No numerical semigroup enumeration or field arithmetic.
"""
from itertools import combinations
from math import comb, gcd
from collections import Counter


def bound(v, Y):
    """Return P, b_1(Q), upper bound on R for a core of width v."""
    t = v - 1 - len(Y)
    letters = (*Y, 0, v)
    words = {0}
    Q = [{0}]
    starts = 0
    shortest = {}
    for degree in range(1, t + 3):
        nxt = {u + j for u in words for j in letters}
        internal = nxt - words - {u + v for u in words}
        Q.append(internal)
        if not internal:
            break
        for u in internal:
            k, r = divmod(u, v)
            if r == 0:
                raise ArithmeticError('endpoint multiple')
            l = degree - k - 1
            # A positive first coordinate of a kernel generator needs 2j<l.
            starts += max(0, (l - 1) // 2)
            cost = k + max(0, l - 2)
            shortest[r] = min(shortest.get(r, cost), cost)
        words = nxt
    if Q[-1] or len(shortest) != v - 1:
        raise ArithmeticError('incomplete core')
    R = min(starts, sum(shortest.values()))

    # Degree n, weight u in the presentation of Q.
    # Vertices are the choices of the last letter j. A special vertex
    # 0 identifies all products already zero in smaller degrees.
    b1 = 0
    for n in range(2, len(Q)):
        fibres = {}
        for z in Q[n - 1]:
            for j in Y:
                fibres.setdefault(z + j, []).append(j)
        b1 -= len(Q[n])
        for u, vertices in fibres.items():
            parent = {j: j for j in [0] + vertices}

            def root(j):
                while parent[j] != j:
                    j = parent[j]
                return j

            for j in vertices:
                for a in Y:
                    if u - j - a in Q[n - 2]:
                        parent[root(j)] = root(a if a in parent else 0)
            b1 += len({root(j) for j in parent}) - 1
    return sum(map(len, Q)), b1, R


def finite_check():
    # t >= 3. Each upper endpoint is inclusive.
    maximum = {2: 15, 3: 25, 4: 17, 5: 21, 6: 16, 7: 18}
    for h, last in maximum.items():
        count = 0
        worst = None
        for v in range(h + 4, last + 1):
            for Y in combinations(range(1, v), h):
                if gcd(v, *Y) != 1:
                    continue
                count += 1
                P, b1, R = bound(v, Y)
                margin = comb(v, 2) + 1 - (P + b1 + R) - (v - 1)
                if margin < 0:
                    if (v, Y, P, b1, R) != (6, (1, 5), 9, 3, 1):
                        raise ArithmeticError((v, Y, P, b1, R))
                    print('Special case', v, Y, P, b1, R)
                else:
                    worst = min(worst, margin) if worst is not None else margin
        print('h =', h, 'v <=', last, 'lists', count, 'least other margin', worst)

    # Small double deletions, used only for the first rank.
    for v in (5, 6):
        dist = Counter()
        for Y in combinations(range(1, v), v - 3):
            if gcd(v, *Y) == 1:
                P, b1, R = bound(v, Y)
                dist[comb(v, 2) + 1 - (P + b1 + R)] += 1
        print('t = 2, v =', v, 'distribution', sorted(dist.items()))
    print('PASS')


if __name__ == '__main__':
    finite_check()

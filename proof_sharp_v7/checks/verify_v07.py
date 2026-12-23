#!/usr/bin/env python3
"""V07 の恒等式・表・例・上界の検算。

有限範囲の数値確認と記号計算であり、証明の代わりではない。
使い方: python3 checks/verify_v07.py   （sympy が必要。数分）
"""
import pathlib, re, sys
from itertools import combinations, product
from math import comb, gcd
import sympy as sp
from sympy import Rational as Q

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from betti import betti, comp, formula
from endpoint_data import core, data

N = 0


def ok(cond, msg):
    global N
    N += 1
    if not cond:
        raise SystemExit("FAIL " + msg)


def zero(expr, msg):
    ok(sp.simplify(expr) == 0, msg)


def C(a, b):
    return comb(a, b) if 0 <= b <= a else 0


def Fmin(i, v):
    return i * C(v, i + 1) + min(C(v, i - 1), C(v, i))


def bsym(x, k):
    return sp.expand(sp.prod([x - j for j in range(k)]) / sp.factorial(k))


def chapter2():
    for m in range(2, 9):
        for w in range(1, 7):
            ok(betti(range(m, m + w + 1))[: min(w, m - 1) + 1] == formula(m, min(w, m - 1)), f"(2.2) {m} {w}")
    for v in range(1, 15):
        for m in range(v + 1, v + 30):
            f = formula(m, v)
            for i in range(1, v + 1):
                ok(Fmin(i, v) <= f[i] <= i * C(v + 1, i + 1), "(2.3), 系1.2")


def chapter3():
    def V(e, d): return e + Q(d) / 2 - Q(3, 2)
    def U(e, d, r, n):
        a, al, B = Q(r * (r + 1), 2), Q(r - 1, n + 1), e + d - 1
        return al * d * V(e, d) + (r - 1 - al) * d + (Q(r + 1, 2) - al) * (B - a) + B * sum(Q(r - 1, j + 1) - al for j in range(2, n))
    def G(e, d, r, n): return d * (V(e, d) + 1) - U(e, d, r, n)
    table = {4: (7, 280, 2443, 762, 1007), 5: (10, 6930, 39380, 28429, 32209), 6: (13, 72072, -7479, 424147, 439591),
             7: (17, 2042040, -12196485, 17076937, 17076937), 8: (21, 739024, -5070732, 8418651, 8250691)}
    for r, (n, l, g, a, b) in table.items():
        A = r * (r + 1) // 2
        g0 = G(r + 1, A, r, n)
        ok((l * g0, l * (G(r + 2, A, r, n) - g0), l * (G(r + 1, A + 1, r, n) - g0)) == (g, a, b), f"3.7 table r={r}")
        ok(a > 0 and b > 0 and g + a > 0 and g + b > 0, "3.7 signs")
    e0, r, n, H, s, t, a, D = sp.symbols("e0 r n H s t a D")
    def Gs(e, d, r, n, a):
        v, B = e + d / 2 - Q(3, 2), e + d - 1
        u = B + (r - 1) * (d + d * (v - 1) / (n + 1) + B * (H - 2 + 2 / (n + 1))) - ((r + 1) / 2 - (r - 1) / (n + 1)) * a
        return d * (v + 1) - u
    g = Gs(e0, a, r, n, a)
    A1, B1, be = Gs(e0 + 1, a, r, n, a) - g, Gs(e0, a + 1, r, n, a) - g, 1 - (r - 1) / (n + 1)
    zero(Gs(e0 + s, a + t, r, n, a) - (g + s * A1 + t * B1 + be * (t * (t - 1) / 2 + s * t)), "(3.14)")
    zero(A1 - (a - 1 - (r - 1) * (H - 2 + (a + 2) / (n + 1))), "(3.15)")
    ar = r * (r + 1) / 2
    g10 = Gs(sp.Integer(10), ar, r, D, ar)
    th = ar * (ar + 22 - r) / (2 * (r - 1) * (ar + 9)) + (2 * r - 3) / (r - 1) - (ar * (ar + 21) + 36) / (2 * (D + 1) * (ar + 9))
    zero(g10 - (r - 1) * (ar + 9) * (th - H), "theta_r")
    A10, b0 = Gs(sp.Integer(11), ar, r, D, ar) - g10, Gs(sp.Integer(10), ar + 1, r, D, ar) - g10
    c, al = ar * (-ar * (D - r + 2) - D * (r - 4) + 3) / (2 * (D + 1)), (r - 1) / (D + 1)
    zero(g10 - (ar + 9) * A10 - c, "g0 = (a+9)a + c")
    zero(b0 - (A10 + 11 - r - 8 * al), "b0")
    psi = ar / 2 - 3 * r / 2 + Q(11, 2) + 3 * (5 * r + 31) / (2 * (ar + 9)) - 17 * (r - 1) / (ar + 3)
    zero(-c / (ar + 9) + 11 - r - 8 * al - psi - (2 * D - ar - 1) * (r - 1) * (ar**2 + 17 * ar + 144) / (2 * (ar + 9) * (D + 1) * (ar + 3)), "psi")
    bb = lambda r: r / 4 + 1 + Q(9, 2) / r
    y = r - 10
    zero(bb(r + 1) - bb(r) - (r + 2) / (ar + 3) - (y**4 + 34 * y**3 + 385 * y**2 + 1472 * y + 112) / (4 * r * (r + 1) * (r**2 + r + 6)), "b(r+1)-b(r)")
    thm = ar * (ar + 22 - r) / (2 * (r - 1) * (ar + 9)) + (2 * r - 3) / (r - 1) - (ar * (ar + 21) + 36) / ((ar + 3) * (ar + 9))
    zero(thm - bb(r) - (r**3 * ((r - 10) * (2 * r + 15) + 2) + r * (111 * (r - 10) + 210) + 972) / (2 * r * (r - 1) * (r**2 + r + 6) * (r**2 + r + 18)), "theta^- - b")
    ok(bb(sp.Integer(10)) - sp.harmonic(28) == Q(1833472237, 80313433200), "H_28")
    ok(G(10, 45, 9, 23) == Q(5845533, 7436429), "r=9")
    # r=3 の余裕
    nn, ss = sp.symbols("nn ss")
    e, d = ss + 4, nn + 6
    zero(d * (e + d / 2 - Q(5, 2)) - 4 * (e + d - 7) - (nn * ss + nn**2 / 2 + Q(7, 2) * nn + 2 * ss + 15), "r=3")
    # (3.8), (3.10)
    for e in range(3, 10):
        for r in range(2, e):
            for d in range(0, 10):
                q, m = e - r, e + d
                R = lambda j, n: (q + j) * C(n + r - 1, j) + j * C(n + r - 1, j + 1)
                for j in range(1, r + 1):
                    L = (e - 1) * C(r - 1, j) - C(r - 1, j + 1)
                    ok(R(j, 0) == L and 2 * (R(j, d) - L) >= d * (2 * e + d - 1) * C(r - 1, j - 1), "(3.8)")
                z = 3
                T = lambda n: 1 + sum(i * C(n, i + 1) * z**i for i in range(1, n))
                ok(T(m) - T(q + 1) == (1 + z)**q * sum(R(j, d) * z**j for j in range(1, d + r + 1)), "(3.10)")


def endpoint():
    """第4・5・6章の上界を、直接計算した P, R, sigma, 語の形と比べる。"""
    top = {1: 12, 2: 12, 3: 10}
    count = 0
    pairs = {(7, 1, 4): (7, 2), (7, 2, 5): (9, 2), (7, 3, 6): (7, 2), (8, 1, 5): (14, 4), (8, 3, 7): (14, 4),
             (8, 1, 4): (9, 2), (8, 2, 5): (9, 2), (8, 3, 6): (9, 2), (8, 4, 7): (9, 2), (8, 1, 3): (14, 3), (8, 5, 7): (14, 3), (8, 3, 5): (9, 2)}
    for q, umax in top.items():
        for u in range(q + 1, umax + 1):
            for off in combinations(range(1, u), q):
                if gcd(u, *off) > 1:
                    continue
                Min = core(off, u)
                P = sum(map(len, Min))
                dist, cur = {0: 0}, {0}
                while len(dist) < u:
                    cur = {(x + a) % u for x in cur for a in off} - set(dist)
                    dist.update({x: 1 + max(dist.values()) for x in cur})
                W = 1 + sum(dist.values())
                second = sum(max(0, (L - 1) // 2) for M in Min for L, _ in M)
                Hx = max(L for M in Min for L, _ in M)
                ok(P <= W, "P<=W")
                t = u - 1 - q
                if q >= 3 and t <= q:
                    ok(W == q + 1 + 2 * t and Hx <= t, "(7.4)")
                if q == 1 and u >= 3:
                    ok(P <= u and second <= C(u - 3, 2), "(5.2)")
                if q == 2:
                    a, b = off
                    h, k0 = u // 2, u - b + a
                    Dset = set()
                    for s, tt in product(range(u), repeat=2):
                        o = s * a + tt * b
                        p = (s + tt - o // u - (o % u > 0), o // u)
                        if p[0] >= 0 and p in Min[o % u]:
                            Dset.add((s, tt))
                    sg = sum((s + 1, tt) not in Dset and (s, tt + 1) not in Dset for s, tt in Dset)
                    ok(len(Dset) == P and W <= 1 + u * u // 4 and C(sg + 1, 2) <= P, "(6.1)")
                    if u >= 4:
                        ok(all(s + tt <= (h if s * tt else u - 2) for s, tt in Dset) and Hx <= u - 3, "(6.5)")
                        E = C(h - k0 + 2, 2) if k0 <= h else 0
                        ok(P <= 2 * u - k0 - 1 + C(h, 2) - E and sg <= min(h + 1, k0), "(6.8), (K1)")
                        ok(P <= 2 * u - h - 2 + C(h, 2), "(6.8)")
                    if (u, a, b) in pairs:
                        ok(P <= pairs[u, a, b][0] and sg <= pairs[u, a, b][1], "LEAN_6_4 table")
                    if 5 <= u <= 8:
                        ok(second <= {5: 0, 6: 1, 7: 2, 8: 7}[u], "補題 6.5")
                if q == 3 and u % 2 == 0 and off[1] == u // 2 and off[2] == off[0] + u // 2 and u >= 8:
                    ok(P <= C(u // 2 + 1, 2) + 1, "antipodal")
                elif q == 3 and u >= 8:
                    ok(6 * W <= u * u + u + 6, "non-antipodal W")
                for d in (1, 2, 3):
                    for m in range(u + 1, 3 * u + 3):
                        if gcd(m, d) == 1:
                            _, _, R, _, z, _ = data(m, d, off, u)
                            ok(R <= z <= min(W - u, second), f"(4.7) {q} {u} {off} {d} {m}")
                            count += 1
    print("endpoint data checked:", count)
    ks = {(b - a, (a, b)) for a, b in combinations(range(1, 7), 2) if b - a == 3}
    ok(len(ks) == 3, "u=7 pairs")
    for k0, want in [(4, 2), (5, 4), (6, 3)]:
        ok(sum(1 for a, b in combinations(range(1, 8), 2) if 8 - b + a == k0 and gcd(gcd(a, b), 8) == 1) == want, "u=8 pairs")


def chapter6():
    u, z = sp.symbols("u z")
    zero((12 * (2 * bsym(u, 3) - (Q(5, 4) * u**2 - 2 * u + 4))).subs(u, 6 + z) - (4 * z**3 + 45 * z**2 + 140 * z + 36), "(6.4)")
    for v in range(4, 60):
        h = v // 2
        diff = 2 * (C(v, 2) + 1 - (C(h, 2) + v + 1 + v * v // 4))
        ok(diff == (h * (h - 5) if v % 2 == 0 else h * h - 3 * h - 2) and (v < 9 or diff >= 0), "(6.9)")
    ok([Fmin(i, 5) for i in range(1, 5)] == [11, 25, 25, 9] and [Fmin(i, 4) for i in range(1, 5)] == [7, 12, 7, 1], "6.4/6.5 targets")
    kept = {0: 6, 1: 8, 2: 8, 3: 6}
    for m in range(6, 40):
        _, Ts, R, _, _, _ = data(m, 1, (1, 3), 4)
        ok(R == 0 and all(T == [(0, -((s - m) // 4))] for s, T in enumerate(Ts)), "LEAN_6_5 kappa")
        ok(kept[m % 4] <= formula(m, 4)[1] == [7, 10, 9, 8][m % 4], "LEAN_6_5 table")
    for u5, r5 in {5: 0, 6: 1, 7: 2, 8: 7}.items():
        ok(2 * u5 + C(u5 // 2, 2) + r5 <= C(u5, 2) + 1, "補題 6.5 の表")
    for k in range(2, 8):  # 6.5節: m = 4k で消えるコア単項式は v^k と z^2 v^(k-1) が生成する
        in_core = lambda n, b: n >= 0 and 0 <= b <= 4 * n and (n, b) != (1, 2)
        for n in range(0, 3 * k + 4):
            for b in range(4 * n + 1):
                if in_core(n, b):
                    dead = any(in_core(n + j, b - 4 * k * j) for j in range(1, n + 2))
                    gen = in_core(n - k, b - 4 * k) or in_core(n - k - 1, b - 4 * k - 2)
                    ok(dead == (b >= 4 * k) == gen, "6.5 の生成元")
    for m in range(8, 25, 4):
        ok(betti([m, m + 1, m + 3, m + 4])[1] <= 6, "6.5 beta1 (4|m)")
    for m in range(6, 18):
        ok(betti([m, m + 1, m + 3, m + 4])[1] <= (6 if m == 6 else kept[m % 4]), "6.5 beta1")


def lex_K(q, h):
    """Hilbert 関数 h の lex 商で K と b_1 を直接数える。"""
    std = {1: {tuple(int(i == j) for i in range(q)) for j in range(q)}}
    K = 0
    for n in range(2, len(h)):
        mons = sorted(p for p in product(range(n + 1), repeat=q) if sum(p) == n)
        std[n] = set(mons[: h[n]])  # 辞書順で小さい方が標準
        for p in std[n]:
            top = max(i for i in range(q) if p[i]) + 1
            K += q - top
    return K


def chapter7():
    for q in range(3, 12):
        for r in range(1, q):
            s = q - r
            for i in range(1, q + 3):
                T = C(s + 1, i - r) + C(r + 1, i - s)
                ok(T <= min(C(q + 2, i - 1), C(q + 2, i)), "T_i")
                lhs = (q + 3) * C(q, i) - C(q, i) - C(q, i + 1) - 2 * C(q, i - 1) - 2 * C(q, i) \
                    + C(s, i - 1 - r) + C(r, i - 1 - s) + C(s, i - r) + C(r, i - s)
                ok(lhs == i * C(q + 1, i + 1) - 2 * C(q, i - 1) + T, "(7.1)")
        for i in range(1, q + 3):
            lhs = (q + 2) * C(q, i) - C(q, i) - C(q, i + 1) - C(q, i - 1) - C(q, i) + (i == q) + (i == q + 1) + (q + 2) * C(q, i - 1)
            ok(lhs == i * C(q + 2, i + 1) + (i == q) + (i == q + 1), "(7.3)")
    t, q, u, z, e = sp.symbols("t q u z e")
    g = t * (q + 1) - (q + 1 + 2 * t) + t * (t - 3) / 2 - 2 * t * (t - 1) / 3
    zero(6 * g - (12 * (q - 4) + 5 * (t - 3)**2 + (t - 3) + 6 * (t - 3) * (q - t)), "(7.8)")
    for qq in range(4, 10):
        for tt in range(2, qq + 1):
            K = 2 if tt == 2 else 2 * tt * (tt - 1) // 3
            R = 0 if tt == 2 else tt
            for i in range(1, qq + 3):
                ok(i * C(qq + 1, i + 1) + K * C(qq - 1, i - 1) + (qq + 1 + 2 * tt) * C(qq, i - 1) + R * C(qq + 1, i - 1) <= i * C(qq + 1 + tt, i + 1), "dense")
    for qq in (4, 5):
        for tt in range(2, qq + 1):
            r = 3 if tt == 2 else tt
            for h2 in range(1, 2 * tt + 1):
                for h3 in range(0, 2 * tt - h2 + 1):
                    if h2 <= C(qq + 1, 2) and h3 <= h2 * qq:
                        # lex として実現できる Hilbert 関数だけを調べる
                        small = sorted(p for p in product(range(4), repeat=qq) if sum(p) == 3)[:h3]
                        s2 = set(sorted(p for p in product(range(3), repeat=qq) if sum(p) == 2)[:h2])
                        if all(tuple(x - (k == j) for k, x in enumerate(p)) in s2 for p in small for j in range(qq) if p[j]):
                            ok(lex_K(qq, [1, qq, h2, h3]) <= (r - 1) * (Q(h2, 3) + Q(h3, 4)), "(7.6)")
    for ee in range(2, 12):
        for uu in range(ee, 40):
            for B in range(uu, uu * uu):
                U = lambda i: B * C(ee, i) - uu * C(ee - 1, i - 1) - C(ee - 1, i + 1)
                if U(2) > 2 * C(uu, 3):
                    break
                ok(all(U(i) <= i * C(uu, i + 1) for i in range(2, ee + 1)), "7.5")
    for ee in range(5, 14):
        for uu in range(ee - 1, 60):
            s, D = ee // 2, uu - ee + 1
            b = D % s
            B = uu + sum(max(D - s * j, 0) for j in range(D + 1))
            ok(B == uu + Q(D * D, 2 * s) + Q(D, 2) + Q(b * (s - b), 2 * s) and B * (ee - 1) <= uu * uu, "(7.9)")
    first = {6: ((u**2 - u + 12) / 6, z**2 / 24 + Q(43, 24) * z + Q(1, 2)), 7: ((u**2 - 3 * u + 20) / 6, 2 * z + 1),
             8: ((u**2 - 2 * u + 25) / 8, Q(3, 32) * z**2 + Q(63, 16) * z + Q(211, 32)), 9: ((u**2 - 4 * u + 36) / 8, z**2 / 16 + Q(17, 4) * z + Q(29, 4))}
    for ee, (B, gap) in first.items():
        s, D = ee // 2, u - ee + 1
        zero(B - (u + D**2 / (2 * s) + D / 2 + Q(s * s // 4, 2 * s)), "B_*")
        zero((bsym(u, 2) + 1 - (Q(ee + 5, 4) * B - u + Q((ee - 1) * ee * (ee + 1), 24))).subs(u, 2 * ee - 2 + z) - gap, "7.7 table")
    zero((bsym(u, 2) + 1 - ((e + 3) / 3 * u**2 / (e - 1) - u + e * (e - 1) / 6)).subs(u, 2 * e - 2 + z)
         - ((e - 1) * (e - 10) / 2 + 1 + (4 * e - 33) / 6 * z + (e - 9) / (6 * (e - 1)) * z**2), "7.7 e>=10")
    U2 = u**2 / (e - 1) * e * (e - 1) / 2 - u * (e - 1) - bsym(e - 1, 3)
    rhs = u / 6 * (2 * u**2 - (3 * e + 6) * u + 6 * e - 2) + bsym(e - 1, 3)
    zero(2 * bsym(u, 3) - U2 - rhs, "7.7 row 2")
    y = sp.symbols("y")
    zero((2 * u**2 - (3 * e + 6) * u + 6 * e - 2).subs(u, 2 * e - 2 + z).subs(e, 7 + y) - (2 * y**2 + 5 * y * z + 12 * y + 2 * z**2 + 21 * z + 4), "7.7 brace")
    zero(rhs.subs(e, 6) - (u - 10) * (u - 3) * (u + 1) / 3, "7.7 e=6")
    for uu, P, R, want in [(6, 8, 0, (44, 31, 8, 0)), (7, 10, 3, (68, 57, 22, 3))]:
        got = tuple(P * C(4, i) + R * C(4, i - 1) - C(4, i + 1) for i in range(2, 6))
        ok(got == want and all(a <= Fmin(i + 2, uu) for i, a in enumerate(got)), "7.4 table")
    ok([Fmin(i, 6) for i in range(2, 6)] == [46, 60, 39, 11] and [Fmin(i, 7) for i in range(2, 6)] == [77, 126, 119, 56], "7.4 targets")
    zero((2 * bsym(u, 3) - (Q(5, 2) * u**2 - 4 * u - 4)).subs(u, 9 + z) - (2 * z**3 + 33 * z**2 + 136 * z + 33) / 6, "7.4 rows")
    zero((bsym(u, 2) + 2 - (5 * u**2 - 7 * u + 90) / 12) - ((u - 8)**2 + 17 * (u - 8) + 6) / 12, "7.4 first")
    zero((Q(5, 2) * (u**2 + u + 6) / 6 - u + 5) - (5 * u**2 - 7 * u + 90) / 12, "7.4 first bound")
    h = sp.symbols("h")
    zero(Q(5, 3) * (h * (h + 1) / 2 + 1) + Q(10, 3) + h**2 - 2 * h - (11 * h**2 - 7 * h + 30) / 6, "antipodal bound")
    zero(h * (2 * h - 1) + 2 - (11 * h**2 - 7 * h + 30) / 6 - ((h - 4)**2 + 9 * (h - 4) + 2) / 6, "antipodal gap")


def examples():
    ex = {(6, 7, 9, 10): ([1, 6, 8, 3, 0], [1, 9, 16, 9, 1]), (5, 6, 13): ([1, 4, 4, 1], [1, 10, 20, 15, 4]),
          (8, 9, 14): ([1, 4, 4, 1], [1, 20, 64, 90, 64, 20, 1])}
    for g, (a, b) in ex.items():
        for p in (2, 3):
            ok(betti(g, p) == a and betti(comp(g), p)[: len(b)] == b, f"example {g}")
    ok(formula(6, 5)[5] == 5 and betti([6, 7, 9, 11])[4] == 0, "example C")
    _, Ts, R, PG, _, _ = data(6, 1, (1, 3), 4)
    ok(Ts == [[(0, 2)], [(0, 2)], [(0, 1)], [(0, 1)]] and (R, PG) == (0, 4), "例A の T_s")
    _, Ts, R, _, _, _ = data(8, 1, (1,), 6)
    ok(Ts[0] == [(0, 3), (1, 2)] and R == 2, "図4")
    # 定理そのものを小さい半群で直接確かめる
    n = 0
    for m in range(3, 8):
        for e in range(3, 6):
            for rest in combinations(range(m + 1, m + 9), e - 1):
                g = (m,) + rest
                if gcd(*g) == 1 and len(set(x for x in g if not any(gen_ok(x, [y for y in g if y != x]) for _ in (0,)))) == e:
                    w = g[-1] - m
                    f = formula(m, min(w, m - 1)) + [0] * 9
                    ok(all(x <= y for x, y in zip(betti(g), f)), f"theorem {g}")
                    n += 1
    print("semigroups checked directly:", n)


def gen_ok(x, gens):
    r = [True] + [False] * x
    for n in range(1, x + 1):
        r[n] = any(n >= y and r[n - y] for y in gens)
    return r[x]


def references():
    """式番号・補題番号・節番号の参照先が本文にあることを確かめる。"""
    txt = "\n".join(p.read_text() for p in sorted((HERE.parent / "chapters").glob("*.md")))
    tags = re.findall(r"\\tag\{([\d.]+)\}", txt)
    ok(len(tags) == len(set(tags)), "duplicate tags")
    alt = "\n".join(p.read_text() for p in (HERE.parent / "lean_route").glob("*.md"))
    for r in set(re.findall(r"\((\d\.\d+)\)", txt + alt)):
        ok(r in tags, f"missing equation ({r})")
    names = set(re.findall(r"\*\*(?:補題|定理|命題|系) (\d\.\d+)", txt))
    for r in set(re.findall(r"(?:補題|定理|命題|系) (\d\.\d+)", txt + alt)):
        ok(r in names, f"missing statement {r}")
    secs = set(re.findall(r"^## (\d\.\d+)", txt, re.M))
    for r in set(re.findall(r"(\d\.\d+)節", txt + alt)):
        ok(r in secs, f"missing section {r}")
    used = set(tags) - set(re.findall(r"\((\d\.\d+)\)", re.sub(r"\\tag\{[^}]*\}", "", txt)))
    print("equations numbered but never cited:", sorted(used))


if __name__ == "__main__":
    for f in (references, chapter2, chapter3, chapter6, chapter7, examples, endpoint):
        f()
        print("ok", f.__name__, flush=True)
    print("all checks passed:", N)

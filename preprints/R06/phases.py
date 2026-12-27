"""Certified changes of the optimal gap polynomial on the positive real axis.
Requires sympy. Breakpoints are represented by rational isolating intervals.
"""
from argparse import ArgumentParser
from itertools import combinations
from sympy import Poly, Rational, intervals, symbols
from envelope import candidates, fixed, choose

z = symbols('z')


def phases(options, digits):
    """Yield adjacent winners and any extra ties at each positive breakpoint."""
    names = sorted(options)
    polys, pairs = [], []
    for x,y in combinations(names,2):
        a = [l-r for l,r in zip(options[x],options[y])]
        if not any(a):
            continue
        while a[0]==0:
            a.pop(0)
        f=Poly.from_list(a[::-1],z)
        if f.degree()>0:
            pairs.append((x,y))
            polys.append(f)
    eps=Rational(1,10**digits)
    roots=intervals(polys,inf=0,eps=eps,strict=True) if polys else []
    v=len(next(iter(options.values())))+1
    def winners(t):
        assert t>0
        return choose(options,[t**i for i in range(v-1)])[1]
    if not roots:
        yield None,winners(1)
        return
    if roots[0][0][0]==0:
        bound=min(Rational(abs(f.TC()),abs(f.TC())+max(map(abs,f.all_coeffs()))) for f in polys)
        roots[0]=((bound/2,roots[0][0][1]),roots[0][1])
    left=winners(roots[0][0][0]/2)
    yield None,left
    for n,((lo,hi),zeros) in enumerate(roots):
        right=winners((hi+roots[n+1][0][0])/2 if n+1<len(roots) else hi+1)
        exact=set(left)
        for idx in zeros:
            x,y=pairs[idx]
            if x in left or y in left:
                exact.update([x,y])
        assert set(right)<=exact
        if set(left)!=exact or set(right)!=exact:
            yield (lo,hi,sorted(exact)),right
        left=right


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument("v",type=int,nargs='+')
    p.add_argument("--digits",type=int,default=7)
    group=p.add_mutually_exclusive_group()
    group.add_argument("--m",type=int)
    group.add_argument("--free",action="store_true")
    args=p.parse_args()
    for v in args.v:
        print("v =",v)
        opt=candidates(v,not args.free) if args.m is None else fixed(v,args.m)
        for item,after in phases(opt,args.digits):
            if item is None:
                print("  near 0",*after)
                continue
            lo,hi,tied=item
            print(" ",str(lo) if lo==hi else f"({lo}, {hi})",*tied,"->",*after)

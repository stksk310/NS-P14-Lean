"""Construct a common example for simultaneous upper bounds on NS-P14 gaps.

Run 'python witness.py 9 --endpoints y1=9 y3=183 y4=335 y9=6'.
Use x1, x2, ... for rank gaps, y1, y2, ... for Betti gaps, total for their sum.
The equals sign specifies an upper bound. Omit --endpoints for the larger
class where the last generator is optional. All output examples have step one.
"""
import argparse
from itertools import combinations
from checks.endpoints import profiles
from checks.koszul import frontier


def candidates(v, both):
    if not both:
        for d, x in enumerate(frontier(v),1):
            m, removed = 1+(v-1)*(v+d), (v,)
            if v == 4 and d != 2:
                m, removed = 13-d, (2,)
            yield x, m, removed
    elif v == 2:
        yield (2,), 3, (1,)
    elif v == 3:
        yield (2,1), 5, (1,)
    else:
        for (kind,d), x in profiles(v).items():
            removed = {'I':(2,), 'J':(1,), 'X':(2,3)}[kind]
            yield x, 3*v+1-d, removed


def data(x):
    y = [a+b for a,b in zip((0,)+x, x+(0,))]
    return {**{f'x{i}':a for i,a in enumerate(x,1)},
            **{f'y{i}':a for i,a in enumerate(y,1)}, 'total':sum(y)}


def solve(v, both, bounds):
    witnesses = list(candidates(v, both))
    legal = data(witnesses[0][0])
    if any(k not in legal for k,a in bounds):
        raise ValueError('unknown gap key, use '+', '.join(legal))
    masks = []
    universe = (1 << len(witnesses))-1
    common = universe
    for k,a in bounds:
        mask = sum(1<<i for i,(x,m,removed) in enumerate(witnesses) if data(x)[k]<=a)
        masks.append(mask)
        common &= mask
    if common:
        x,m,removed = witnesses[(common & -common).bit_length()-1]
        return dict(source=tuple(m+j for j in range(v+1) if j not in removed),
                    target=tuple(range(m,m+v+1)), gaps=data(x))
    # A minimum-cardinality conflict. Remove duplicate tests first.
    indices = list({mask:i for i,mask in enumerate(masks)}.values())
    for size in range(1,5 if both else 3):
        for I in combinations(indices,size):
            live = universe
            for i in I:
                live &= masks[i]
            if not live:
                return dict(conflict=[bounds[i] for i in I])
    raise AssertionError('no conflict found in the predicted range')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('v', type=int)
    p.add_argument('--endpoints',action='store_true')
    p.add_argument('bounds',nargs='*',help='e.g. y1=9 x4=200 total=650')
    args = p.parse_intermixed_args()
    if args.v < 2:
        p.error('v must be at least 2')
    try:
        bounds = [(k,int(b)) for k,b in (s.split('=') for s in args.bounds)]
        out = solve(args.v,args.endpoints,bounds)
    except ValueError as exc:
        p.error(str(exc))
    for k,a in out.items():
        print(k, '=', a)


if __name__ == '__main__':
    main()

"""Endpoint-preserving rank gaps in R05, v >= 4. Python 3.9+, no dependencies.
A coefficient tuple starts with the first rank gap, so multiply its evaluation
by z*(1+z) to recover the Betti gap at z. Labels specify representative omissions.
"""
from math import comb
from fractions import Fraction
from argparse import ArgumentParser


def free(v, D):
    q = v - 2
    return tuple(comb(q,i-1) + max(D-i,0)*comb(q+1,i-1) + max(i-D,0)*comb(q+1,i)
                 for i in range(1,v))


def interior(v, D):
    q = v - 2
    return tuple(f + min(D*comb(q,i), (v-D)*comb(q,i-1)) - q*(i==q-1) - 2*(i==q)
                 for i,f in enumerate(free(v,D),1))


def edge(v, D):
    q = v - 2
    return tuple(f + (min((D-1)*comb(q,i), (v-D+1)*comb(q,i-1))
                      if D!=1 else comb(q+1,i)*(i<=q)) - (i==q)
                 for i,f in enumerate(free(v,D),1))


def fixed(v,m):
    """All candidate vectors for a short progression (independent of the step)."""
    if v<4 or m<v+2:
        raise ValueError('Need v>=4 and m>=v+2.')
    D = (1-m)%v or v
    if m==v+2:
        y = list(interior(v,D))
        y[v-4] += v-3
        return {'boundary':tuple(y)}
    options = {'I'+str(D):interior(v,D), 'E'+str(D):edge(v,D)}
    if v==5 and D==1 and m>=15:
        options['X1'] = (3,14,15,4)
    if v==5 and D==2:
        options['X2'] = (4,9,11,3)
    return options


def candidates(v, retained=True):
    """One representative of each needed vector. Some ties are redundant."""
    if v < 4:
        raise ValueError('Need v>=4.')
    if not retained:
        out = {'F'+str(d):free(v,d) for d in range(1,v)}
        if v==4:
            out.update(I1=interior(4,1), I3=interior(4,3))
        return out
    out = {}
    for d in range(1,v):
        if d!=2 or v<=5:
            out['I'+str(d)] = interior(v,d)
        if 2<=d<=v-4:
            out['E'+str(d)] = edge(v,d)
    if v==5:
        out.update(X1=(3,14,15,4),X2=(4,9,11,3))
    return out


def choose(vectors, weights):
    if any(w<0 for w in weights) or len(weights)!=len(next(iter(vectors.values()))):
        raise ValueError('Supply v-1 nonnegative weights.')
    scores = {k:sum(x*w for x,w in zip(vec,weights)) for k,vec in vectors.items()}
    best = min(scores.values())
    return best, [k for k,s in scores.items() if s==best]


if __name__ == '__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('v',type=int)
    problem=p.add_mutually_exclusive_group()
    problem.add_argument('--free',action='store_true',help='drop the right endpoint requirement')
    problem.add_argument('--m',type=int,help='fix a short progression of multiplicity m')
    mode=p.add_mutually_exclusive_group()
    mode.add_argument('--z',type=Fraction,default=Fraction(1))
    mode.add_argument('--weights',type=Fraction,nargs='+')
    args=p.parse_args()
    if args.z<=0:
        p.error('z must be positive')
    vec=fixed(args.v,args.m) if args.m is not None else candidates(args.v,not args.free)
    weights=args.weights or [args.z**j for j in range(args.v-1)]
    val,labels=choose(vec,weights)
    print('weighted rank minimum',val)
    if not args.weights:
        print('Betti gap at',args.z,'=',val*args.z*(1+args.z))
    for label in labels:
        print(label,vec[label])

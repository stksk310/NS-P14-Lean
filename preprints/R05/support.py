"""Which Pareto vectors can be unique winners for a strictly positive linear form?
All calculations are rational. Labels refer to vectors, not individual sources.
"""
from fractions import Fraction as Q
from math import comb
from argparse import ArgumentParser
from envelope import candidates


def certificate(v,d):
    """Return (optimal cost, primal vector, dual vector), indexed by i.
    The primal has M=1. The dual multipliers certify the lower bound.
    """
    k=v-4
    if not 3<=d<=k:
        raise ValueError("Expected 3 <= d <= v-4")
    a={i:Q(v-i,v-1) for i in range(d,v)}
    b={i:a[i]*Q(v-1-i,i) for i in range(d,k+1)}
    y={i:Q(0) for i in range(d,v)}
    lam={i:Q(0) for i in range(d,k+1)}
    lam[k]=b[k]/(1+a[k])
    skip=k>d and v>15
    if skip:
        lam[k]=b[k-1]/(2+a[k-1])
    tail=mass=Q(0)
    for i in range(k,d-1,-1):
        if i<k:
            lam[i]=(b[i]-tail-(1+a[i])*mass)/(1+a[i])
        mass+=lam[i]
        tail+=mass
    s=Q(1)
    for i in range(d,k+1):
        if skip and i==k-1:
            y[i]=2*s/(2+a[i])
            s-=y[i]
            break
        y[i]=s/(1+a[i])
        s-=y[i]
    y[k+1]=s
    y[v-1]=(1-sum(a[i]*y[i] for i in range(d,v-1)))/a[v-1]
    cost=sum(y[i]*b[i] for i in b)
    assert cost==tail and min(lam.values())>=0 and min(y.values())>=0
    return cost,y,lam


def active(v):
    """A smallest list for the entire family of nonnegative linear objectives."""
    out=candidates(v)
    for d in range(3,v-3):
        if certificate(v,d)[0]>=d-2:
            del out['I'+str(d)]
    return out


def expose(v,d):
    """Exact strictly positive separating weights or None for a redundant I_d."""
    cost,y,_=certificate(v,d)
    if cost>=d-2:
        return None
    w=[Q(0)]*(v-1)
    w[0]=d-2
    for i,p in y.items():
        w[i-1]=p/comb(v-1,i-1)
    options=candidates(v)
    x=options['I'+str(d)]
    # Break any remaining ties by varying degree d, then all degrees.
    def perturb(direction):
        step=Q(1)
        for z in options.values():
            if x==z:
                continue
            diff=[a-b for a,b in zip(z,x)]
            margin=sum(t*r for t,r in zip(diff,w))
            move=sum(t*r for t,r in zip(diff,direction))
            assert margin>0 or (margin==0 and move>0)
            if move<0:
                step=min(step,margin/(-2*move))
        for j,delta in enumerate(direction):
            w[j]+=step*delta
    perturb([int(i==d) for i in range(1,v)])
    perturb([1]*(v-1))
    return w


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('v',type=int)
    p.add_argument('--d',type=int,help='give a primal-dual certificate for one interior vector')
    args=p.parse_args()
    if args.d is None:
        print('Pareto',*candidates(args.v))
        print('linear',*active(args.v))
    else:
        v,d=args.v,args.d
        cost,y,lam=certificate(v,d)
        print('cost',cost,'threshold',d-2,'exposed',cost<d-2)
        print('primal',*(str(t) for t in y.values()))
        print('dual',*(str(t) for t in lam.values()))
        witness=expose(v,d)
        if witness:
            print('weights',*map(str,witness))

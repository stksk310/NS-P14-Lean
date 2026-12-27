"""Recover arithmetic-progression residues using indexed rank or Betti observations.
Only use the residue decoder for a full progression. Entries are c1,... or b1,...
and the residue D is in 1,...,L. This module uses the standard library only.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb


def T(n):
    return (1,)+tuple(i*comb(n,i+1) for i in range(1,n))


def entries(b,L):
    c=1
    data={}
    for i in range(1,L+1):
        data['b'+str(i)]=b[i] if i<len(b) else 0
        c=data['b'+str(i)]-c
        if i<L:
            data['c'+str(i)]=c
    assert c==0 and not any(b[L+1:])
    return data


def runner(L):
    b=list(T(L))+[0]
    for j,extra in ((L-3,L-2),(L-2,2)):
        b[j]+=extra
        b[j+1]+=extra
    return entries(b,L)


def params(L,key):
    return L+int(key[0]=='b'),int(key[1:])


def full(L,D):
    v=entries(T(L+1),L)
    for key in v:
        n,i=params(L,key)
        v[key]-=min(D*comb(n-1,i),(L-D)*comb(n-1,i-1))
    return v


def winners(L,data,metric):
    def cost(D):
        v=full(L,D)
        if metric=='hamming':
            return sum(v[k]!=x for k,x in data.items())
        return max(Fraction(abs(v[k]-x),comb(*params(L,k))) for k,x in data.items())
    dist={d:cost(d) for d in range(1,L+1)}
    low=min(dist.values())
    return low,[d for d in dist if dist[d]==low]


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('L',type=int)
    p.add_argument('readings',nargs='+',help='e.g. b1=24 c2=61')
    p.add_argument('--metric',choices=['hamming','max'],default='hamming')
    args=p.parse_args()
    L=args.L
    if L<4:
        p.error('L must be at least 4')
    try:
        data={k:Fraction(x) for k,x in (s.split('=') for s in args.readings)}
    except (ValueError,ZeroDivisionError):
        p.error('Expected b1=24 or c2=5/2 etc.')
    cap=runner(L)
    if len(data)!=len(args.readings) or not data.keys()<=cap.keys():
        p.error('Use distinct observations b1,...,bL or c1,...,c(L-1)')
    for k,x in data.items():
        valid=L>=(5 if k[0]=='b' else 6)
        verdict='full' if x>cap[k] else 'incomplete' if valid else 'inconclusive'
        print(k,'if exact:',verdict,'proper upper bound',cap[k])
    dist,ds=winners(L,data,args.metric)
    print('Assuming a full progression, best distance',dist)
    for d in ds:
        print('D',d,'m mod L',(1-d)%L)

"""Recover omissions from two evaluations of the Betti polynomial.
Default arguments 1 and 2. Supply the unnormalized B(z) as integers or fractions.
The threshold and nearest point estimates are asymptotic. With an a priori
upper bound on omissions one can check the sufficient finite threshold test.
"""
from fractions import Fraction as F
from argparse import ArgumentParser

def scale(L,z):
    """T_{L+1}(z) for z a positive integer."""
    return ((L*z-1)*(1+z)**L+1+z)//z

def constants(a,b):
    if not 0<a<b:
        raise ValueError('Require 0 < first < second.')
    ratio=F(1,1+a)+F(a,1+b)
    return (1-ratio)/(1+ratio),2*ratio/(1+ratio)

def normalize(L,b1,b2,a,b):
    constants(a,b)
    if L<4 or min(b1,b2)<=0:
        raise ValueError('Require L >= 4 and positive values.')
    return F(b1)/scale(L,a),F(b2)/scale(L,b)

def threshold(L,b1,b2,a=1,b=2):
    """Smallest index crossing the separating line."""
    x,y=normalize(L,b1,b2,a,b)
    _,level=constants(a,b)
    for j in range(L):
        if x+a*y>level:
            return j
        x*=1+a
        y*=1+b
    return None

def certified(L,tmax,eps=F(0),a=1,b=2):
    """Check the finite sufficient condition using exact rational squares."""
    eps=F(eps)
    limit,_=constants(a,b)
    if L<4 or tmax<0 or eps<0:
        raise ValueError('Require L >= 4 and nonnegative bounds.')
    if L<6*tmax or eps>=limit:
        return False
    for z in (a,b):
        u=1+z
        A=2+F(1+4*z+4*z*z+z**3,u*u)  # z is an integer >= 1
        H=F(scale(L,z),u**(L+1))
        room=(limit-eps)*H/((1+eps)*u)-(A+F(1,u))*tmax-F(1,u*z)
        if room<=0 or room*room<=F(L*L*z,u*u*(L+1)):
            return False
    return True

def project(x,y,z1,z2):
    def point(c):
        return (1-min(c,z1*(1-c)),1-min(c,z2*(1-c)),c)
    points=[point(c) for c in (F(0),F(z1,1+z1),F(z2,1+z2),F(1))]
    for (a,b,c),(d,e,f) in zip(points,points[1:]):
        u,v=d-a,e-b
        r=max(0,min(1,((x-a)*u+(y-b)*v)/(u*u+v*v)))
        yield (x-a-r*u)**2+(y-b-r*v)**2, (c+r*(f-c))%1

def nearest(L,b1,b2,a=1,b=2):
    x,y=normalize(L,b1,b2,a,b)
    best=None
    answers=set()
    for j in range(L):
        if x>=1 and y>=1 and best is not None and (x-1)**2+(y-1)**2>best:
            break
        for d,r in project(x,y,a,b):
            if best is None or d<best:
                best=d
                answers=set()
            if d==best:
                answers.add((j,r))
        x*=1+a
        y*=1+b
    return best,sorted(answers)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('L',type=int)
    p.add_argument('value1',type=F)
    p.add_argument('value2',type=F)
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--second',type=int,default=2)
    p.add_argument('--max-holes',type=int,help='Known upper bound on the number of omissions')
    p.add_argument('--noise',type=F,default=F(0),help='Known relative error bound, default 0')
    args=p.parse_args()
    if args.noise<0 or (args.max_holes is not None and args.max_holes<0):
        p.error('Bounds must be nonnegative.')
    data=(args.L,args.value1,args.value2,args.first,args.second)
    try:
        count=threshold(*data)
        dist,winners=nearest(*data)
    except ValueError as exc:
        p.error(str(exc))
    print('Supremal asymptotic relative tolerance',constants(*data[-2:])[0])
    print('Threshold estimate of omissions',count)
    if args.max_holes is not None:
        if certified(args.L,args.max_holes,args.noise,*data[-2:]):
            if count is None or count>args.max_holes:
                print('Readings contradict the supplied assumptions.')
            else:
                print('Threshold certified under the stated bounds and progression hypotheses.')
        else:
            print('Finite sufficient condition inconclusive.')
    print('Asymptotic nearest point estimate. Squared distance',float(dist))
    for t,y in winners:
        print('omissions',t,'residue fraction modulo 1',float(y))

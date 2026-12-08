"""Finite arithmetic sanity checks; not a Lean build or a proof."""
from fractions import Fraction as Q
from math import log, exp, prod, floor

def factors(n):
    out=[]; p=2
    while p*p<=n:
        while n%p==0: out.append(p); n//=p
        p+=1
    if n>1: out.append(n)
    return out

def f1(n,c):
    return prod((c*Q(p,p-1) for p in set(factors(n))),start=Q(1))
def f2(n):
    f=factors(n)
    return prod((f.count(p)+1)*(f.count(p)+2)//2 for p in set(f))
P=lambda k:4*k*k+56*k+244
npoly=0
for k in range(1001):
    assert P(k)-Q(3,4)*P(k+1)==(k+4)**2
    npoly+=1
for q in [Q(0),Q(1,4),Q(1,2),Q(2,3),Q(3,4)]:
    s=Q(0)
    for k in range(100):
        s+=(k+4)**2*q**k
        assert s<=244
        npoly+=1
ncuts=0
for T in [*range(4,101),200,500,1000,5000]:
    y=T**.25
    for m in range(1,T+1):
        a,b=4*m-1,m
        l=sorted([(p,0) for p in factors(a)]+[(p,1) for p in factors(b)])
        d=1;i=0
        while i<len(l) and d<=y:
            p,_=l[i]
            if d*p>T: break
            d*=p;i+=1
        pre,post=l[:i],l[i:]
        a0=prod(p for p,t in pre if t==0);b0=prod(p for p,t in pre if t==1)
        a1=prod(p for p,t in post if t==0);b1=prod(p for p,t in post if t==1)
        assert a0*a1==a and b0*b1==b and a0*b0==d<=T
        for c in [Q(201,100),Q(21,10),Q(3)]:
            assert f1(a,c)<=f1(a0,c)*f1(a1,c)
            assert f2(b)<=f2(b0)*f2(b1)
            assert f1(a1,c)*f2(b1)<=6**len(post)
            ncuts+=1
nbucket=0
for L in [2000,5000,10000,100000,1000000,100000000]:
    for lp in [401,450,500,700,1000,2000,L/4]:
        if not 400<lp<=L/4: continue
        j=floor(L/lp); r=100*j/L; lz=L/j
        assert j>=4 and 0<=r<=.25 and lp<=lz+1e-7 and lz<=L
        assert abs(r*lz-100)<1e-7
        assert 6*j*log(6)-25*j<=-j
        nbucket+=1
print(f'Polynomial / finite geometric bounds: {npoly} cases passed')
print(f'Tagged divisor splits and weight bounds: {ncuts} cases passed')
print(f'Large-prime bucket parameters (synthetic logarithms): {nbucket} cases passed')
print('These checks are not Lean elaboration or kernel verification.')

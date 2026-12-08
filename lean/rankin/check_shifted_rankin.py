from math import gcd, log, exp, isqrt
from fractions import Fraction

def factors(n):
    out=[]
    p=2
    while p*p<=n:
        while n%p==0:
            out.append(p); n//=p
        p+=1
    if n>1: out.append(n)
    return out

counts=0
for T in range(1,101):
    for d in range(1,T+1):
        for e in range(1,T//d+1):
            h=sum(d and (4*m-1)%d==0 and m%e==0 for m in range(1,T+1))
            assert h <= T//(d*e)+1
            assert h*d*e <= 2*T
            if h: assert gcd(d,e)==gcd(d,4)==1
            counts+=1
print('Finite CRT inequalities:',counts)
counts=0
for T in [4,8,16,32,100,1000,5000]:
    for m in range(1,T+1):
        ps=sorted(factors(m)+factors(4*m-1))
        assert gcd(m,4*m-1)==1
        P=1; j=0
        while j<len(ps) and (P*ps[j])**4<=T:
            P*=ps[j];j+=1
        if j==len(ps) or ps[j]**4>T:
            assert P**4<=T
            assert len(ps)-j<=12
            assert all(p**4>T for p in ps[j:])
        else:
            P*=ps[j]
            assert P**4>T and P*P<=T
            assert all(p<=ps[j] for p in ps[:j+1])
            assert all(p>=ps[j] for p in ps[j+1:])
        counts+=1
print('Sorted prime-prefix cases:',counts)
# Exact telescoping for the untilted local weights (r=0).
counts=0
for c in [Fraction(21,10),Fraction(5,2),Fraction(3)]:
    for p in [2,3,5,7,11,13,17,19,23,29]:
        for f in [lambda a: 1 if a==0 else c*p/(p-1),lambda a: Fraction((a+1)*(a+2),2)]:
            for k in range(1,21):
                ds=[f(0)]+[f(e)-f(e-1) for e in range(1,k+1)]
                assert min(ds)>=0 and sum(ds)==f(k)
                counts+=1
print('Exact local divisor increments:',counts)
print('These are finite checks, not Lean kernel validation.')

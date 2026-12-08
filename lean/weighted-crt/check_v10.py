"""Independent finite arithmetic checks, not Lean verification."""
from math import gcd,lcm,prod
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(10); checks={}
def check(name,condition):
    assert condition,name
    checks[name]=checks.get(name,0)+1
def blocks(a):
    lo=0;hi=1
    while lo<a:
        h=min(a,hi);yield lo,h;lo=h;hi*=2
def local(q,a,e,x,r):
    return all((x//q**l) % q**(min(h,e)-l)==(r//q**l)%q**(min(h,e)-l) for l,h in blocks(a) if l<e)
for q in (2,3,5,7,11):
    for a in range(1,13):
        for e in range(a+1):
            check('prefix cost',sum(h for l,h in blocks(a) if l<e)<=4*e)
            for _ in range(30):
                x,r=[rng.randrange(q**a) for i in range(2)]
                check('exact prefix test',local(q,a,e,x,r)==(x%q**e==r%q**e))
for q in (2,3,5,7):
    for a in range(1,7):
        n=q**a
        if n>20000:continue
        for m in (q**e for e in range(a+1)):
            counts={r:0 for r in range(m) if gcd(r,m)==1}
            for x in range(n):
                if gcd(x,n)==1:counts[x%m]+=1
            check('uniform reduction',len(set(counts.values()))==1)
for B in range(2,23):
    qs=[q for q in range(2,B+1) if all(q%p for p in range(2,q))]
    full=[(q,max(e for e in range(1,B+1) if q**e<=B)) for q in qs]
    N=lcm(*range(1,B+1))
    for _ in range(150):
        fixed=[rng.choice((True,False)) for _ in qs]
        M=prod(q**a for (q,a),f in zip(full,fixed) if f)
        U=N//M
        check('coprime factors',gcd(M,U)==1)
        r=rng.randrange(M);u=rng.randrange(U)
        x=(r+M*((u-r)*pow(M,-1,U)%U))%N
        check('CRT reconstruction',x%M==r and x%U==u)
        R=rng.randint(2,B);b=rng.randrange(R)
        fs=[]
        for q,a in full:
            e=0;t=R
            while t%q==0:e+=1;t//=q
            fs.append(e)
        ok=all((r-b)%q**e==0 if f else local(q,a,e,u,b) for (q,a),f,e in zip(full,fixed,fs))
        check('exact forbidden DNF term',ok==((x-b)%R==0))
        check('multiplicative width',prod(q**sum(h for l,h in blocks(a) if l<e) for (q,a),f,e in zip(full,fixed,fs) if not f)<=R**4)
# Check asymmetric lemma for finite independent-coordinate rare cylinder events.
for _ in range(150):
    n=6;space=list(product(range(4),repeat=n));E=[]
    for j in range(4):
        S=tuple(sorted(rng.sample(range(n),rng.choice((2,3,4)))))
        pat=tuple(rng.randrange(4) for i in S);E.append((S,pat))
    p=[F(1,4**len(S)) for S,_ in E];w=[2*v for v in p]
    if all(p[i]<=w[i]*prod(1-w[j] for j in range(len(E)) if i!=j and set(E[i][0])&set(E[j][0])) for i in range(len(E))):
        a=F(sum(all(any(x[k]!=v for k,v in zip(S,pat)) for S,pat in E) for x in space),len(space))
        check('asymmetric LLL survival',a>=prod(1-z for z in w))
for k,v in checks.items(): print(k+':',v)
print('TOTAL:',sum(checks.values()))

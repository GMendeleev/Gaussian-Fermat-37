"""Finite checks for Gaussian37Reviewed.pdf. Run with Python 3.9+ (no dependencies)."""
from math import comb
from itertools import product
if not __debug__:
    raise RuntimeError("Run without -O so that assertions are checked.")
p, q, t = 37, 149, 5
I = range(1,19)
assert (44**2+1)%q == 0 and pow(t,p,q)==1 and t!=1
H = {1,44,105,148}
assert {pow(i,p,q) for i in range(1,q)} == H
assert not any((-a-b)%q in H for a,b in product(H,repeat=2))

# Slot 0,1,2 or 3 means x,y,z or no base, respectively.
hits = []
for a,b in product(range(4),repeat=2):
    P = [(50 if a==j else 1)*(-38 if b==j else 1)%q for j in range(3)]
    for h,k in product(H,repeat=2):
        x,y = h*pow(P[1],-1,q)%q, k*pow(P[0],-1,q)%q
        if (x**p+y**p)%q: continue
        if (x+y)%q:
            ok = (x+y)*P[2]%q in H
        else:
            ok = p*x**(p-1)*pow(P[2],-1,q)%q in H
        if ok: hits.append((a,b,x,y))
assert sorted(hits)==sorted((2,2,h,q-h) for h in H)
print("Surviving assignments:",sorted(hits))

# Relative class number factors, using the 37-adic Teichmueller lift mod 37^2.
res = []
for k in range(2,36,2):
    n = sum(a*(-1)**((a-1)//2)*pow(a,p*k,p*p)
            for a in range(1,148,2) if a%p)
    assert n%p==0
    res.append((n//p)*pow(4,-1,p)%p)
assert all(res)
print("B_1 residues:",res)

# Fourth power followed by the exponent in the order-37 group modulo 149.
L={pow(t,i,q):i for i in range(p)}
def ell(x): return L[pow(x,4,q)]
def d(i): return (2-pow(t,i,q)-pow(t,-i,q))%q
def row(s,j):
    return {i:ell((d(s*j)-d(s*i))*pow(d(s*i),-1,q)) for i in I if i!=j}
for s,j in product([1,2],I):
    assert len(set(row(s,j).values()))>1
for j,k in product(I,repeat=2):
    x,y=row(1,j),row(2,k)
    common=sorted(x.keys() & y.keys())
    a=common[0]
    for m in range(1,p):
        assert any((x[i]-x[a]-m*(y[i]-y[a]))%p for i in common)
counts=[]
for n in (3,4,5):
    count=0
    for j,k in product(I,repeat=2):
        x,y=row(1,j),row(2,k)
        count+=len({(x[a]-16*y[a])%37 for a in range(1,n+1) if a!=j and a!=k})<=1
    counts.append(count)
assert counts==[6,1,0]
print("Fixed slope 16:",counts)
print("All 324 pairs exclude affine proportionality with nonzero slope.")

# Truncated ring F_37[T]/T^36. Entries are coefficients in ascending order.
def mul(a,b):
    return [sum(a[j]*b[i-j] for j in range(i+1))%p for i in range(36)]
def unit(i):
    a=[comb(i,j+1)%p for j in range(36)]
    return mul(mul(a,a),[(-1)**j*comb(i+j-2,j) for j in range(36)])
def lg(a):
    b=[x*pow(a[0],-1,p)%p for x in a]; b[0]=0
    v=b; w=[0]*36
    for j in range(1,36):
        w=[(x+(-1)**(j+1)*pow(j,-1,p)*y)%p for x,y in zip(w,v)]
        v=mul(v,b)
    return w
def rank(M):
    M=[list(r) for r in M]
    r=0
    for c in range(len(M[0])):
        i=next((i for i in range(r,len(M)) if M[i][c]%p),None)
        if i is None: continue
        M[r],M[i]=M[i],M[r]
        M[r]=[a*pow(M[r][c],-1,p)%p for a in M[r]]
        for j in range(r+1,len(M)):
            M[j]=[(a-M[j][c]*b)%p for a,b in zip(M[j],M[r])]
        r+=1
    return r
A=list(zip(*[lg(unit(i)) for i in range(2,19)]))
ranks=[rank(A)]
for s in [1,2]:
    B=[ell(d(s*i)*pow(d(s),-1,q)) for i in range(2,19)]
    ranks.append(rank(A+[B]))
assert ranks==[16,17,17]
print("Ranks:",ranks)

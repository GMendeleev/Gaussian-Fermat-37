"""Independent certificates for the Gaussian exponent 37 draft. Python 3.9+."""
from itertools import product
from math import isqrt
if not __debug__: raise SystemExit("Assertions required. Remove -O.")
p,q=37,149
assert all(all(n%j for j in range(2,isqrt(n)+1)) for n in (p,q))
F=range(1,q)
I=range(1,19)
H={x for x in F if x**4%q==1}
assert 44 in H and 44**2%q==q-1 and len(H)==4
assert all((-a-b)%q not in H for a,b in product(H,repeat=2))
# Enumerate all ordered nonzero residues directly.
xy=[(x,y) for x,y in product(F,repeat=2) if (x**p+y**p)%q==0]
assert len(xy)==5476
hits=[]
for a,b in product(range(4),repeat=2):
    P=[1]*4
    P[a]*=6+44
    P[b]*=6-44
    for x,y in xy:
        if x*P[1]%q not in H or y*P[0]%q not in H: continue
        if (x+y)*P[2]%q not in H|{0}: continue
        f=sum(x**(36-j)*(-y)**j for j in range(37))
        if f*pow(P[2],-1,q)%q in H|{0}: hits.append((a,b,x,y))
assert sorted(hits)==sorted((2,2,h,q-h) for h in H)
print("Direct residue enumeration:",sorted(hits))

# Product of the 17 character numerators via a circulant determinant.
# Exact integer determinant using Bareiss elimination with row pivoting.
def det(rows):
    A=[list(r) for r in rows]
    sign=prev=1
    for k in range(len(A)-1):
        j=next((i for i in range(k,len(A)) if A[i][k]),None)
        if j is None:return 0
        if j!=k:
            sign=-sign
            A[k],A[j]=A[j],A[k]
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                v=A[i][j]*A[k][k]-A[i][k]*A[k][j]
                A[i][j],r=divmod(v,prev)
                assert not r
        prev=A[k][k]
    return sign*A[-1][-1]
assert len({pow(2,j,p) for j in range(36)})==36
C=[sum(a*(1 if a%4==1 else -1) for a in range(1,148,2)
       if a%p in {pow(2,j,p),-pow(2,j,p)%p}) for j in range(18)]
print("Character sums:",C)
assert sum(C)==0
# Add 1 to each coefficient: trivial eigenvalue 18, others unchanged.
N=det([[1+C[(j-i)%18] for j in I] for i in I])
from fractions import Fraction
Bprod=Fraction(N,18*148**17)
assert Bprod.numerator%37 and Bprod.denominator%37
print("Product of the 17 B_1 factors:", Bprod)

# W=2-z-z^-1. u_a=delta_a/W via Chebyshev recursion.
# Compute coefficients modulo W^18, then take f'/f modulo W^17.
U=[[0]*18,[1]+[0]*17]
for a in range(1,18):
    U.append([(2*U[a][j]-U[a-1][j]-(U[a][j-1] if j else -2))%p
              for j in range(18)])
def deriv(f):
    out=[]
    for j in range(17):
        w=(j+1)*f[j+1]-sum(f[j-i]*out[i] for i in range(j))
        out.append(w*pow(f[0],-1,p)%p)
    return out
M=list(zip(*(deriv(f) for f in U[2:])))
print("Derivative determinant:",det(M)%p)
def delta(a):return (2-pow(5,a,q)-pow(5,-a,q))%q
assert pow(5,37,q)==1 and len({delta(a) for a in I})==18
def residue(x):
    return next(i for i in range(p) if pow(5,i,q)==pow(x,4,q))
for s in [1,2]:
    row=[residue(delta(s*j)*pow(delta(s),-1,q)) for j in range(2,19)]
    print("Augmented minors",s,[det(M[:j]+M[j+1:]+[row])%p for j in range(17)])
# Compare rows without taking discrete logarithms of their entries.
def fourth(s,j,a):
    w=-pow(5,s*j,q)
    z=pow(5,s*a,q)
    f=(w+z)*(w+pow(z,-1,q))*pow(delta(s*a),-1,q)
    return pow(f,4,q)
rows={(s,j):[fourth(s,j,a) for a in I] for s,j in product([1,2],I)}
for (s,j),r in rows.items():
    assert [a for a in I if not r[a-1]]==[j]
    assert len(set(r)-{0})>=2
counts=[]
for n in range(3,19):
    failures=0
    for j,k in product(I,repeat=2):
        pairs=[(a,b) for a,b in zip(rows[1,j][:n],rows[2,k][:n]) if a*b]
        if not pairs: failures+=1; continue
        x,y=pairs[0]
        failures+=any(all((a*pow(y,c,q)-x*pow(b,c,q))%q==0 for a,b in pairs)
                      for c in range(1,37))
    print("Columns",n,"surviving pairs",failures)
    counts.append(failures)
    if not failures:break
assert not failures
assert counts == [103,13,0]
assert Bprod == -17101357056
assert det(M)%p==0
assert n==5
for s,want in [(1,36),(2,30)]:
    row=[residue(delta(s*j)*pow(delta(s),-1,q)) for j in range(2,19)]
    assert det(M[1:]+[row])%p==want
print("All independent certificates passed.")

#set document(title:"The Gaussian Fermat equation at exponent 37")
#let teal=rgb("#096764")
#set page(paper:"us-letter",margin:(x:0.88in,y:0.86in),header:text(9pt,fill:teal)[NUMBER THEORY    /    RESEARCH DRAFT    •    FOR INDEPENDENT REVIEW],footer:context [Gaussian Fermat equation   /   37 #h(1fr) #counter(page).display("1 / 1",both:true)])
#set text(size:11.3pt,fill:rgb("#182638"))
#set par(leading:0.62em)
#show heading: set text(fill:teal,size:15pt)
#text(size:22pt,weight:"bold")[The Gaussian Fermat equation at exponent 37]
#block(fill:rgb("#edf6f4"),inset:11pt,width:100%)[
*Proposed theorem.* If $a,b,c in ZZ[i]$ satisfy $a^37+b^37=c^37$, then $a b c=0$. The same follows for every positive multiple of 37 by taking powers.
]
This draft gives a computer-assisted argument using standard class number and unit theorems. Two Python programs check the finite calculations by different methods. The Lean companion covers selected calculations and conditional deductions. The field argument remains outside Lean. No priority claim is made.

*Outline.* Reduction modulo 149 places both primes above 37 on one base. In a fixed extension, two residue maps detect a unit obstruction to extracting 37th roots. Removing it produces an iteration with growing valuations, contradicting finiteness of a fixed unit equation.

= 1. Forcing the primes above 37 onto one base
Put $p=37$, $q=149$. Given a nonzero triple with $a^p+b^p=c^p$, set $(x,y,z)=(a,b,-c)$. Oddness gives $x^p+y^p+z^p=0$. By unique factorization in $ZZ[i]$ we may divide out a common factor, making the entries pairwise coprime. Reduce modulo the prime given by $i mapsto 44$ in $FF_q$. Nonzero $p$th powers form $H={1,-1,44,-44}$. No three elements of $H$ sum to zero (direct check). Thus exactly one entry vanishes. Permute so it is $z$.

For $w=x,y,z$, let $P_w$ be the product of those primes $6+i,6-i$ that divide $w$, with empty product 1. Each prime can occur in at most one slot. For the other two entries $u,v$, write
$ u^p+v^p=(u+v) F(u,v), quad F(U,V)=(U^p+V^p)/(U+V) $
where $F$ denotes the polynomial quotient. A common prime divisor of the factors divides $p$, since $F(-v,v)=p v^(p-1)$. At a prime above $p$ dividing $w$, reduction forces $u+v=0$ in the residue field. Expanding around $u=-v$ shows $F$ has valuation exactly 1 there: its constant term has valuation 1 and all other terms have valuation at least 2. Away from $p$ each valuation of either factor is a multiple of $p$. At a prime dividing $P_w$, the valuation of $u+v$ is therefore $37v(w)-1$. Since $37 equiv 1 mod 4$, every Gaussian unit is its own 37th power. Thus $P_w(u+v)$ and $F(u,v)/P_w$ are Gaussian $p$th powers.

In $FF_q$ the two prime factors become $50,-38$. Therefore $x P_y,y P_x in H$. For each of the 16 slot assignments we test the 16 possibilities for these two residues, requiring $x^p+y^p=0$. If $x+y != 0$ require $(x+y)P_z in H$; otherwise require $p x^(p-1)/P_z in H$. In the second case $F(x,y)=p x^(p-1)$ is nonzero modulo 149, so the quotient must belong to $H$. The first check in `verify37.py` leaves precisely
$ P_z=37, quad P_x=P_y=1, quad (x,y)=(h,-h) quad (h in H). $
In particular both Gaussian primes over 37 divide $z$, and $x/y equiv -1$ at the chosen prime over 149.

#pagebreak()
= 2. The field and two tests on its units
Choose a primitive 37th root $zeta$. Write $K=QQ(zeta+zeta^(-1))$, $L=K(i)$, $I={1,dots,18}$, and $delta_a=2-zeta^a-zeta^(-a)$ for $a in I$. The extension $L/K$ is imaginary quadratic over a totally real field. It is unramified and split at the prime over 37 since $-1$ is a square in $QQ_37$. The field $K$ has degree 18, with 37 totally ramified. At each prime $P$ of $L$ above 37 normalize $v_P(37)=18$. Then
$ v_P(delta_a)=1, quad v_P(delta_a-delta_b)=1 quad (a != b). $
These elements are units elsewhere. Indeed $delta_a=(1-zeta^a)(1-zeta^(-a))$ and the difference factors, up to a root of unity and sign, into $(1-zeta^(a+b))(1-zeta^(a-b))$. In the full cyclotomic field each factor has valuation one. The product has valuation two there, hence valuation one in the real subfield by ramification index two.

In $QQ(zeta,i)$, inversion of $zeta$ fixing $i$ has fixed field $L$. Complex conjugation on $L$ fixes its maximal real subfield $K$ and negates $i$. Since $149 equiv 1 mod 148$, take primes of the full field by reducing its integers via $i mapsto 44$, $zeta mapsto 5^s$ for $s=1,2$. Restrict the primes to $L$ to obtain $Q_s$. The element $zeta$ itself lies outside $L$. Here 5 has order 37. Define $ell_s(u)$ for a local unit by $5^(ell_s(u))=u^4$ in $FF_149$, so $ell_s$ takes values in $FF_37$ and kills 37th powers.

Fix one $P$ above 37. Its completion is the completion of $K$ at 37. Set $W=delta_1$, a uniformizer. Modulo 37 its integer ring is $R=FF_37[W]/(W^18)$: the 18 powers from 0 through 17 have distinct valuations below 18 and give a basis. Define
$ cal(L)(f)= f'(W)/f(W) mod W^17 $
on local units after reduction. This is well defined since the derivative of a multiple of $W^18$ vanishes modulo $W^17$. The product rule makes this homomorphism additive on products. It kills 37th powers.

*Rank calculation.* Let $U$ be the units of $L$. By Dirichlet’s theorem $U/U^37$ has dimension 17 since $L$ has 18 complex places and does not contain $zeta$ (the prime 37 has ramification index 18). Take the 17 units $u_a=delta_a/delta_1$, $2<=a<=18$. Put $u_0=0$, $u_1=1$. The cosine addition identity gives the polynomial recurrence
$ u_(a+1)=2+(2-W)u_a-u_(a-1). $
Form the $17 times 17$ matrix $M$ with columns $cal(L)(u_a)$ in increasing $a$, rows in degrees 0 through 16. Its determinant is zero. Delete the first row and append the row $(ell_s(u_a))_a$. The two augmented determinants modulo 37 are *36 and 30*, respectively (Appendix A). Hence the unit classes form a basis, $M$ has rank 16, and each $ell_s$ is injective on the same one-dimensional kernel of $cal(L)$.
 
#pagebreak()
= 3. Why the class number of L is prime to 37
For clarity, any relation among the $u_a$ modulo powers would give a column relation in each augmented matrix. Thus nonzero determinant proves independence without assuming anything about class numbers. The same units are independent modulo 37th powers in $K$ since any relation there would persist in $L$. They are squares of the standard real cyclotomic units $zeta^((1-a)/2)(1-zeta^a)/(1-zeta)$, where division by 2 in the exponent is modulo 37. Those units and $-1$ generate the real circular units for prime conductor. Their index in the units of $K$ is $h(K)$ by the cyclotomic unit index theorem [1]. Write $E_K$ for the units and $C$ for the circular units. The 17 independent classes span, so $E_K=C E_K^37$. Powering by 37 is surjective on the finite quotient $E_K/C$, hence injective. Its order is prime to 37.

For the relative class number apply the abelian CM class number formula [2]:
$ h(L)/h(K)= Q_L w_L product_(chi " odd") (-B_(1,chi)/2). $
The Hasse unit index $Q_L=[E_L:mu(L) E_K]$ is 1 or 2. Since $mu(L) inter E_K={1,-1}$, we have $2[E_L:E_K]=Q_L w_L$ as in [2]. Here $w_L$ counts roots of unity and is prime to 37, and the characters are taken at primitive conductor. The odd characters of $L$ are $chi_(-4) omega^k$ for $k=0,2,dots,34$, with $omega$ the Teichmüller character modulo 37 under a fixed 37-adic embedding. This follows from the direct product of the character groups of $K$ and $QQ(i)$. The $k=0$ term has $B_(1,chi)=-1/2$. For positive $k$ the conductor is 148 and
$ B_(1,chi)=1/148 sum_(1<=a<=148, gcd(a,148)=1) a chi_(-4)(a) omega(a)^k. $
For $37$-adic units $a$, $omega(a) equiv a^37 mod 37^2$ by Fermat’s little theorem and uniqueness of the lifted root of unity. The script computes the numerator modulo $37^2$, checks divisibility by 37, divides by 37 and then by 4 modulo 37. In increasing order of positive $k$ it gives
$ 19,16,12,29,8,24,30,3,35,24,29,19,5,4,27,29,2. $
None vanishes. Consequently $37$ does not divide $h(L)$.

#block(fill:rgb("#edf6f4"),inset:11pt,width:100%)[
*Consequence.* If $r in L^times$ has every finite valuation divisible by 37, then $r=epsilon alpha^37$ for a global unit $epsilon$ and $alpha in L^times$. Indeed $(r)=frak(a)^37$ for a fractional ideal whose class must be trivial. The unit class is unique modulo $U^37$, since a field element whose power is a unit is itself a unit.
]
The argument uses only $L$, with the involution $zeta mapsto zeta^(-1)$ fixing $i$ in the larger cyclotomic field. No regularity assumption on 37 is used. Appendix A verifies the relative calculation again as an exact integer product.

#pagebreak()
= 4. The invariant and the factors
Fix a finite set $S$ of finite primes of $L$ containing the primes over 37 and 149 and the support of $x y z$. Call a nonzero element an $S$-unit if its valuation vanishes outside $S$. Start with $t=x/y$. 

*Iteration lemma.* For every $t in L$ satisfying the three conditions below, there exists $t'$ satisfying the same conditions for the same $L,S$, with $m'_P=2m_P-37$ at both primes. Only the initial $t$ must come from $QQ(i)$. Sections 4–6 prove the lemma.
+ $t$ and $t^37+1$ are $S$-units, and all finite valuations of $t^37+1$ are multiples of 37.
+ At both $P$ over 37, $t$ is a unit and $m_P=v_P(t^37+1)>37$.
+ At both $Q_s$, $t$ is a unit and $t^37+1$ vanishes modulo $Q_s$.

These hold initially by Section 1 and $t^37+1=-(z/y)^37$. In particular each initial $m_P$ is at least $18 dot 37$. The fixed set $S$ need not be effectively known.

Define
$ g_a=t^2+(zeta^a+zeta^(-a))t+1, quad
 f_a=g_a/delta_a=(t+1)^2/delta_a-t. $
Then $t^37+1=(t+1) product_(a in I) g_a$. No factor is zero. At any finite prime away from 37 where $t$ is a unit, the factors are pairwise coprime locally: the differences $g_a-g_b$ are units and $g_a(-1)=delta_a$ is a unit. Hence the valuation of each $f_a$ is divisible by 37 there. If $t$ has positive valuation, all $f_a$ are units; if negative they all have valuation $2v(t)$. In particular every ratio $f_a/f_b$ is an $S$-unit with valuations divisible by 37 away from 37.

At a prime $P$ above 37, $t equiv -1$ by reduction. Put $d=v_P(t+1)>=1$. Each $g_a=(t+1)^2-delta_a t$ has valuation 1. Consequently $m_P=d+18$, each $f_a$ is a unit, and for distinct $a,b$,
$ v_P(f_a/f_b-1)=2d-1=2m_P-37. $
This follows by subtracting the formulas for $f_a,f_b$ and using Section 2. In particular the ratios are 1 modulo 37 locally.

By Section 3 write $f_a/f_1=epsilon_a alpha_a^37$ with global units $epsilon_a$. Applying $cal(L)$ at the fixed prime $P$ shows that all $[epsilon_a]$ lie on the single kernel line of Section 2. Indeed $alpha_a$ is a local unit there, since the ratio and $epsilon_a$ have valuation zero. Its 37th power contributes zero to the logarithmic derivative. To make the next descent step, we must show that these classes vanish.

#pagebreak()
= 5. Two reductions force the unit classes to vanish
At $Q_s$, $t^37=-1$ in the residue field. Thus either $t=-1$ there, or $t=-5^(plus.minus s j_s)$ for a unique $j_s in I$. In the first case every $f_a$ reduces to 1. Hence $ell_s(epsilon_a)=0$ for all $a$, and injectivity on the kernel line gives the desired vanishing.

Suppose instead that both indices $j_1,j_2$ exist. Write $D(r)=2-5^r-5^(-r)$ in $FF_149$. Since $(t+1)^2/t=D(s j_s)$, for $a != j_s$ we obtain
$ f_a/t equiv (D(s j_s)-D(s a))/D(s a) mod Q_s. $
Denote the exponent of 5 in the fourth power of this nonzero residue by $R_s(a)$. Omit the exceptional index at each prime. For any $a,b$ outside both exceptions, taking ratios gives
$ R_s(a)-R_s(b)=ell_s(epsilon_a)-ell_s(epsilon_b). $
Indeed the field element $alpha_a/alpha_b$ is a local unit because the ratio of the $f$’s is. Here we only take the residue of the quotient of the two field elements. Either element individually could have nonzero valuation when the reference index 1 is exceptional. Let $A$ contain rows of $M$ in degrees 1 through 16. Its rank is 16 and $ker A=ker M$. The linear functional $r mapsto det([A;r])$ obtained by appending a row vanishes exactly on the row space of $A$. As $36-16 dot 30 equiv 0 mod 37$, the row $ell_1-16 ell_2$ belongs to that space. Thus on the kernel $ell_1=16 ell_2$. Consequently $R_1(a)-16 R_2(a)$ must be constant on the common available indices.

Among 324 ordered pairs, the first script finds 6, 1 and 0 surviving pairs when restricted to available indices through 3, 4 and 5 respectively. Appendix B checks all nonzero slopes independently. Hence at least one prime has $t equiv -1$. The first case then gives $f_a/f_b in (L^times)^37$ for every pair.

*Excluding a single exception.* Now even one exceptional index is impossible. At such a prime all $f_a/f_b$ with $a,b != j_s$ would be powers of local units of exponent 37. This forces $R_s$ to be constant on its 17 available indices. Both scripts check that no such row is constant. Therefore $t equiv -1$ and $f_a equiv 1$ at both primes. This conclusion holds for every input satisfying Section 4.

#pagebreak()
= 6. The iteration stays in one fixed set of primes
Choose $t' in L$ with $(t')^37=-f_2/f_1$, possible since 37 is odd. There is no extension of the field in this step. By Section 4 this is the root of an $S$-unit, so its valuation is zero outside $S$. Subtracting the two factors gives
$ (t')^37+1=(t+1)^2 (1/delta_1-1/delta_2)/f_1. $
This is nonzero because $t != -1$ and $delta_1 != delta_2$. At each finite prime away from 37 the parenthesized difference is a unit. The following table lists all possibilities for the normalized valuation $v$, writing $r=v(t)$, $a=v(t+1)$ and $b=v(f_1)$.

#align(center)[#table(columns:4,stroke:0.4pt+rgb("#b8cccc"),inset:6pt,
[$r$],[$a$],[$b$],[$v((t')^37+1)=2a-b$],
[$r>0$],[0],[0],[0],
[$r<0$],[$r$],[$2r$],[0],
[$r=0$],[$a>=0$],[$b>=0$],[$2a-b in 37 ZZ$])]
In the last row at most one of $a,b$ is positive, and each is divisible by 37 by local coprimality and the input condition on $t^37+1$. A negative output valuation is allowed. Outside $S$ the input $t$ is a unit, so all factors of $t^37+1$ are integral. Their product is a unit, hence each is a unit and $a=b=0$. At both $Q_s$, Section 5 gives $f_2/f_1 equiv 1$, so $t'$ is a unit and its 37th power is $-1$ modulo each prime. We need no assumption that $t'$ itself reduces to $-1$ before applying Section 5 again.

At both $P$ over 37 the new element is a unit. The exact difference valuation from Section 4 gives
$ m'_P=2m_P-37, quad m'_P-37=2(m_P-37)>0. $
Thus $m'_P$ is divisible by 37 and strictly exceeds $m_P$. All three hypotheses of Section 4 hold again.

= 7. Finiteness gives a contradiction
The construction can therefore be repeated with the same field and the same finite set $S$. At either fixed prime $P$, induction gives $m_P(n)=37+2^n(m_P(0)-37)$. Thus the second coordinates below have pairwise distinct valuations, giving infinitely many distinct solutions
$ (U,V)=(-t^37,1+t^37), quad U+V=1 $
in $S$-units of $L$. Adjoin all archimedean places to $S$ when applying the $S$-unit theorem [3], which permits only finitely many solutions. This excludes the initial triple. Finally $a^(37k)+b^(37k)=c^(37k)$ gives a solution at exponent 37 on $(a^k,b^k,c^k)$. For positive $k$ nonzero bases have nonzero powers, so $a b c=0$. #h(1fr) $square$

#pagebreak()
= Appendix A. Two exact certificates
*Unit rank.* For each $u_a=sum_j c_j W^j$ obtained from Section 2, $c_0=a^2$ modulo 37 by induction. Compute the coefficients of its logarithmic derivative successively by
$ m_j = ((j+1)c_(j+1)-sum_(h=0)^(j-1) c_(j-h)m_h)/c_0, quad 0<=j<=16. $
Use the representatives 0 through 36 in the integer matrix. The program `audit37.py` uses fraction-free determinant elimination with exact divisions. The determinant of $M$ and the two minors augmented as in Section 2 are $0,36,30$ modulo 37. In particular even the 16 retained rows are independent.

The original script `verify37.py` provides a separate rank calculation. In the larger local ring with $zeta=1+T$ modulo 37, $T^36=0$ and $W=-T^2/(1+T)$. Substitution is injective on $R$ since the leading degrees are distinct. The script uses the logarithm of the unit divided by its constant term, truncated after degree 35. All denominators are invertible. In $R$ the derivative of this logarithm is precisely $cal(L)$ modulo $W^17$, and on polynomials of zero constant term this derivative is injective. Hence the kernel is the same. The independently computed ranks are 16, 17 and 17.

*Relative product.* The residue 2 generates $FF_37^times$. For $0<=j<=17$, form
$ C_j=sum_(1<=a<148, a equiv plus.minus 2^j mod 37) a chi_(-4)(a). $
Dividing the entries by 148 gives the following vector, whose sum is zero:
$ (-1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1,1,1,1,1,-1,1). $
The 17 nontrivial Fourier sums of $C$ are the numerators at conductor 148 in Section 3. Indeed the even characters on the quotient by signs take 2 to each 18th root of unity once. The trivial sum is zero because at this conductor we omitted multiples of 37; the primitive conductor-4 factor is treated separately in Section 3.

Add 1 to each $C_j$. This replaces just the trivial eigenvalue by 18. Applying the circulant matrix to the vectors of successive powers of each 18th root gives
$ det((1+C_((j-i) mod 18))_(i,j=0)^17)/(18 dot 148^17) = -17101357056 equiv 24 mod 37. $
This independently verifies the required nondivisibility without 37-adic lifting.

#pagebreak()
= Appendix B. Independent residue checks
*Entry into the iteration.* The second program enumerates every pair $x,y in FF_149^times$ satisfying $x^37+y^37=0$ (5,476 pairs). It tries all 16 distributions of the two factors of 37, including the option of dividing no base. It evaluates the polynomial $F(x,y)$ by summing its 37 terms, avoiding division by $x+y$. The output again consists of precisely the four pairs in Section 1 with both factors on $z$.

*The exceptional rows.* For $s=1,2$ and $j in I$, put $w=-5^(s j)$, $v=5^(s a)$ and compute
$ A_(s,j)(a)=(((w+v)(w+v^(-1)))/(2-v-v^(-1)))^4 mod 149. $
The only zero is at $a=j$. Replacing $w$ by its inverse multiplies all entries by a common nonzero factor, so the choice of sign has no effect on row ratios. For available indices this is the fourth power of $f_a$ at that residue. The factor $t^4$ cancels from ratios. Thus the affine relation in Section 5 would require, writing $X=A_(1,j)$ and $Y=A_(2,k)$,
$ X(a) Y(b)^c = X(b) Y(a)^c mod 149 $
for all common available $a,b$ and some $c in {1,dots,36}$. Testing against the first common available $b$ suffices by division. The counts below use all 324 ordered pairs $(j,k)$, allowing $j=k$.

#align(center)[#table(columns:4,stroke:0.4pt+rgb("#b8cccc"),inset:6pt,
[Indices tested],[$1,dots,3$],[$1,dots,4$],[$1,dots,5$],
[Pairs admitting at least one slope],[103],[13],[0])]
The program separately checks nonconstancy of each row on all 17 nonzero entries.

*Reproduction.* Run `python verify37.py` and `python audit37.py` with Python 3.9 or newer and assertions enabled. Neither script requires external packages. Both verify finite computations only. They do not check the deductions in a proof assistant.

#pagebreak()
= Appendix C. Lean companion and check log
The file `Gaussian37.lean` uses Lean 4.24.0 and its standard library. The type `GInt` represents a Gaussian integer as an ordered pair of integers with the usual addition and multiplication. The norm is multiplicative, so nonzero powers stay nonzero.

*Two theorem statements.* The theorem `fermat37n` takes the exponent-37 case as input. The theorem `paper37` instead takes `FieldBridge`. For any hypothetical counterexample this premise supplies a finite list of valuations containing some $m>37$ and closed under $v mapsto 2v-37$ for $v>37$. Mathematically, list the valuations of the second coordinates from admissible inputs at one fixed prime. The unit theorem bounds this list and the iteration lemma gives closure.

Lean proves the exact recurrence formula and independently derives the contradiction by showing the $n$th entry is at least $m+n$. Each entry of a list of natural numbers is bounded by its sum. Taking $n$ equal to that sum gives a contradiction. The code prints the full bridge and final types, so the external premise is visible.

*What the checks cover.* The following results were obtained with assertions enabled in both scripts and with Lean’s kernel evaluating the indicated finite tests.

#table(columns:(1fr,1fr,1fr),inset:5pt,stroke:0.4pt+rgb("#b8cccc"),
[Calculation],[Result],[Implementation],
[Initial assignments],[4 surviving cases],[Both scripts, Lean `forced`],
[Character factors],[17 nonzero entries],[`verify37.py`, Lean `factors`],
[Product modulo 37],[24],[`audit37.py`],
[Ranks / determinants],[16,17,17 / 0,36,30],[First / second script],
[Fixed slope 16],[6,1,0],[First script, Lean `counts`],
[All slopes],[103,13,0],[Second script],
[Individual rows],[36 nonconstant],[Both scripts, Lean `single`])
The Lean residue checks are separate computations. Lean does not derive the field implication from these checks. In particular the class number, unit arguments and application of the $S$-unit theorem remain mathematical arguments in this draft.

= References
#set text(size:10.5pt)
[1] L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., Springer, 1997, Chapter 8, especially Theorem 8.2 (index of real cyclotomic units for prime-power conductor).

[2] R. Sharifi, #link("https://www.math.ucla.edu/~sharifi/notes/iwasawa.pdf")[#text(fill:teal)[_Iwasawa Theory_]], Theorem 4.2.20, relative class number formula for abelian CM fields. See also Washington, Chapter 4.

[3] #link("https://www.math.brown.edu/dabramov/MA/s1516/254/MA254-Siegel.pdf")[#text(fill:teal)[_The S-unit equation_]], Brown University course notes, finiteness theorem for two terms. Include the archimedean places in $S$ when applying the theorem.

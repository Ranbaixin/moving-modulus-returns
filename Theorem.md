# Uniform counts of visits to rational grids in a Fibonacci recurrence with a moving modulus

**Abstract.** Consider the sequence that starts with two ones and reduces each new Fibonacci sum modulo its index. We bound, uniformly in the starting index, the number of terms within a fixed distance of the lines $a_n=jn/q$, $0\le j\le q$. The bound is $O_q((1+\log(K+1))X/\log(2+X))$ in every interval of $X\ge2$ indices, where $K$ is the distance allowed in the vertical coordinate. For each fixed value the set of indices producing it has upper Banach density zero. The proof uses two nearby visits to reduce a denominator in a finite Fibonacci recurrence. An elementary descent and a finite integer check exclude the periodic solutions that a long window would otherwise produce.

## 1. The counting theorem

Write $\mathbb N=\{0,1,\ldots\}$ and take least nonnegative remainders in
$$
a_0=a_1=1,\qquad a_{n+2}=(a_n+a_{n+1})\bmod(n+2)\quad(n\ge0).
$$
This is the sequence indexed as [OEIS A096535](https://oeis.org/A096535). For integers $q\ge1$ and $K\ge0$, set
$$
E_{q,K}=\{n\in\mathbb N\mid \exists j\in\{0,\ldots,q\},\ |q a_n-nj|\le qK\},\qquad
V(s,X)=\#(E_{q,K}\cap[s,s+X)).
$$
An index contributes once even if several numerators work. For $n>0$ the condition puts $a_n/n$ within $K/n$ of the grid. Let $F_0=0$, $F_1=1$ and $F_{j+2}=F_j+F_{j+1}$.

**Theorem 1.** Choose any $g\in\mathbb N$ with $2^g>2q(2K+9)$ and put
$$
 C=4q^2+1+8g,\qquad T_w=(2K+5)qF_w.
$$
For all $s,X,w\in\mathbb N$,
$$
 s\ge T_w\ \Longrightarrow\ V(s,w+1)\le C, \tag{1}
$$

$$
 V(s,X)\le T_w+C\left\lceil\frac{X}{w+1}\right\rceil. \tag{2}
$$
In particular, for $q=1,K=0,g=5$ every interval $[s,s+w]$ with $s\ge5F_w$ contains at most 45 zeros. Here $w$ measures the difference between the endpoints. The number of indices is $w+1$. The bound in (2) is independent of the starting index, even though the count itself can change under translation.

For $H\subseteq\mathbb N$ define
$$
 d^*(H)=\limsup_{X\to\infty}\ \sup_{s\in\mathbb N}
       \frac{\#(H\cap[s,s+X))}{X}.
$$

**Corollary 2.** For fixed $q,K$ one has $d^*(E_{q,K})=0$. For every $k\in\mathbb N$ one has $d^*(\{n:a_n=k\})=0$. For $X\ge1$ there is an explicit bound
$$
 (1+\lfloor\log_2 X\rfloor)V(s,X)
 \le CX. \tag{3a}
$$
For $X\ge2$ we also have
$$
 \sup_{s\ge0}V(s,X)\ll_q
 \frac{(1+\log(K+1))X}{\log(2+X)}. \tag{3b}
$$

The question whether every $k$ occurs infinitely often asks for a hit beyond every prescribed index. These upper bounds give no such existence statement. Indeed, a finite set has zero upper Banach density, as does the infinite set of squares because an interval of length $X$ contains at most $1+\sqrt X$ squares.

## 2. Carries and growth

Write $Lf_i=f_i+f_{i+1}-f_{i+2}$ whenever the three terms are defined. For $n\ge2$ let $c_n=\lfloor(a_{n-2}+a_{n-1})/n\rfloor$. Then $La_i=(i+2)c_{i+2}$, with $c_n\in\{0,1\}$ by the initial values and $0\le a_n<n$ for $n\ge2$. Two successive terms cannot vanish. Indeed, $a_j=a_{j+1}=0$ for $j\ge2$ implies $a_{j-1}\equiv0\bmod(j+1)$, hence $a_{j-1}=0$. Descent would reach $a_1=0$.

**Growth estimate.** An integer sequence with $Lf=0$ on a segment of at least $2j$ terms, $j\ge2$, is identically zero if $|f_i|<F_j$ throughout. Renumber the first $2j$ terms from zero. Put $x=f_{j-2}$ and $y=f_{j-1}$. If $xy\ge0$ and the pair is nonzero, then $|f_{2j-1}|=F_j|x|+F_{j+1}|y|\ge F_j$. If $xy<0$, backward recursion gives $|f_0|=F_{j-1}|x|+F_{j-2}|y|\ge F_j$. A zero pair propagates in both directions.

## 3. From visits to a short period

Suppose $l<r$ are hits in $E_{q,K}$, $l\ge2$, and
$$
 W=r-l\ge3,\qquad D_0=qF_W,\qquad l\ge(2K+5)D_0.
$$
Choose the corresponding grid fractions as $v_l,v_r$. On this window solve the first equation below and define $b$ by the second.
$$
 Lv_i=c_{i+2},\qquad b_i=a_i-i v_i,\qquad Lb_i=2v_i+v_{i+1}. \tag{4}
$$
The last identity follows by substitution. In the first equation the coefficient of $v_{l+1}$ in $v_r$ is $F_W>0$. Its other terms are integer combinations of $v_l$ and the carries. Thus there is a unique solution and all $D_0 v_i,D_0 b_i$ are integers.

**Control at the inclusive cutoff.** Shift the intercept by one slope and set
$$
 H_i=b_i-v_i=a_i-(i+1)v_i,\qquad E=\max_{l\le i\le r}\max(0,-v_i,v_i-1).
$$
Then $LH_i=v_i+v_{i+2}$ and $|H_l|,|H_r|\le K+1$. We claim that
$$
 M=\max_{l\le i\le r}|H_i|\le\max(K+4+3E,3+4E).
$$
Check a maximizing position. At distance at least two from each endpoint,
$$
 3H_i-H_{i-2}-H_{i+2}=v_{i+2}+v_{i+1}+v_{i-1}-v_{i-2}
$$
gives $3M\le2M+3+4E$. At $r-1$ use
$$
 2H_{r-1}=H_{r-3}+b_r+v_{r-2}-v_{r-3}-v_{r-1}
$$
to get $2M\le M+K+2+3E$. The endpoints themselves satisfy the claim.

At $l+1$ choose a common sign for $f_j=\pm H_{l+j}$ so that $f_1=M$. Then $Lf_0\le2+E$ because $v_l\in[0,1]$, and $Lf_j\le2+2E$ throughout. If $f_1>K+4+3E$, the recurrence and $f_0\ge-K-1$ give $f_2>1+2E$ and $f_3>K+3+3E$. This contradicts the right endpoint bound if $W=3$. Otherwise $f_4>K+2+3E$. Both $f_3,f_4$ exceed $K+2+3E\ge2+2E$, so induction gives the same strict lower bound up to $f_W$, again impossible. This proves the claim.

If $E>0$, it is attained at an interior index $i\ge l+1$ and $E\ge1/D_0$. Since $0\le a_i<i$, we would have $|H_i|\ge(i+1)E$. Yet $D_0\ge2$ and the hypothesis on $l$ give
$$
 (i-2)E\ge2K+5-1/D_0>K+4,\qquad
 (i-3)E\ge2K+5-2/D_0>3,
$$
contradicting the bound on $M$. Thus $0\le v_i\le1$ and $|b_i|\le K+5\le B$, where $B=2K+9$. At a hit $i>l$ we now have
$$
 i|v_i-j/q|\le |b_i|+K\le2K+5<i/D_0.
$$
Both fractions have denominator dividing $D_0$, so $v_i=j/q$. At $l$ the chosen slope is already on the grid. This is why equality in the cutoff is allowed.

**Denominator reduction.** Let $h$ be the smallest gap between successive hits in $[l,r]$, realized at $u,u+h$. Modulo one, (4) gives
$$
 v_{u+h}\equiv F_{h-1}v_u+F_hv_{u+1}.
$$
Both $qv_u$ and $qv_{u+h}$ are integral. It follows that $D=qF_h$ clears the denominators of $v_u,v_{u+1}$ and hence, by recurrence in both directions, of every $v_i,b_i$ in the window. This is the step that replaces the full width $W$ by the short gap $h$.

Let $P=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$. Since $P^h=F_{h-1}I+F_hP$ and $\det P=-1$, taking determinants gives $F_{h-1}^2\equiv(-1)^h\bmod F_h$. Hence $P^{4h}\equiv I\bmod F_h$. Write $U=P^{4h}$. The matrices
$$
 S_j=I+U+\cdots+U^{j-1},\qquad S_0=0,
$$
are integer combinations of $I,P$ because $P^2=P+I$. Among $S_0,\ldots,S_{q^2}$ two agree modulo $q$. Their difference is $U^i S_d$ for some $i\ge0$, $1\le d\le q^2$. As $U$ is invertible modulo $q$, $S_d\equiv0\bmod q$. Consequently
$$
 P^{4hd}-I=(U-I)S_d\equiv0\bmod qF_h.
$$
This product argument works even if $q$ and $F_h$ have common factors. Put $p=4hd$. Iterating (4) modulo one now gives $v_{i+p}\equiv v_i\bmod1$ whenever both indices lie in the window. To use a two-coordinate state at the right endpoint, extend the recurrence modulo one by one step.

## 4. The interior and the width bound

To distinguish slopes zero and one, put $Y_i=v_i-1-b_i$. We have $Y_i\le B$. From (4),
$$
 3Y_i-Y_{i-2}-Y_{i+2}
   =v_{i-2}-1-v_{i-1}-v_{i+1}-v_{i+2}\le0.
$$
If $v_i=1$, then $Y_i=i-a_i\ge1$. Suppose $i$ lies at least $2g$ from both endpoints. In one of the two directions the value two steps away is at least $3Y_i/2$. In that direction the next two values at spacing two are at least $7Y_i/2$ and $9Y_i$, by successive use of the same inequality. Thereafter each step at least doubles the value because the preceding value is no larger than the current one. We have $g\ge5$, so after $g$ steps the value is at least $9\cdot2^{g-3}>B$, impossible. Thus on
$$
 J=[l+2g,r-2g]
$$
we have $0\le v_i<1$ and the congruence with shift $p$ becomes equality.

Suppose for contradiction that
$$
 W\ge(4q^2+2)h+8g-1.
$$
Since $p\le4q^2h$, the overlap has $|J|-p=W-4g+1-p\ge2(h+2g)$ terms. On the indices $i,i+p\in J$ the integers $D(b_{i+p}-b_i)$ satisfy the homogeneous Fibonacci recurrence by (4). Their absolute values are bounded by
$$
 2DB=2qBF_h<2^g F_h\le F_{h+2g},
$$
where $F_{j+2}\ge2F_j$ for $j\ge1$. The growth estimate gives $b_{i+p}=b_i$ throughout this overlap.

There are at least $p+2$ successive indices in $J$. Extend $v,b$ periodically from its first $p$ positions to all of $\mathbb Z$. The two overlapping positions ensure that the equations
$$
 0\le v_i<1,\quad v_{i+2}=\{v_i+v_{i+1}\},\quad
 Lb_i=2v_i+v_{i+1} \tag{5}
$$
hold for all residues, where $\{x\}=x-\lfloor x\rfloor$ denotes fractional part. Comparing $a_{i+p}$ and $a_i$ gives $p v_i\in\mathbb Z$ at two consecutive positions. The recurrence modulo one propagates this to all positions. Thus $b_i+i v_i\in\mathbb Z$ for every integer $i$, since translation by $p$ changes this expression by $p v_i$.

The periodic-pair lemma in the appendix forces $v=b=0$. This contradicts the absence of consecutive zeros in the original sequence on $J$. We conclude that
$$
 W<(4q^2+2)h+8g-1. \tag{6}
$$

## 5. Counting over translated intervals

Suppose $s\ge T_w$ and let $m=V(s,w+1)$. The assertion (1) holds at once if $m\le3$. Otherwise take the first and last hits as $l,r$. Then $3\le W\le w$, so $l\ge(2K+5)qF_W$. The $m-1$ gaps each have length at least $h$. Inequality (6) gives
$$
 (m-1)h\le W<(4q^2+2)h+8g-1\le Ch,
$$
where the last inequality follows from $(8g-1)(h-1)\ge0$. Thus $m\le C$ by integrality. For (2) remove the at most $T_w$ indices less than $T_w$, then partition the remaining interval into at most $\lceil X/(w+1)\rceil$ blocks of length at most $w+1$. A final short block can be extended to the right. This also handles $X=0$ and $w=0$.

For an explicit density threshold fix $r\in\mathbb N$, take $w=2rC$ and put
$$
 X_0=2rT_w+w+1.
$$
For every $X\ge X_0$ and every $s\ge0$, (2) gives
$$
 2rV(s,X)\le 2rT_w+w\left\lceil X/(w+1)\right\rceil
 \le 2rT_w+X+w<2X.
$$
The same threshold works simultaneously for all starting indices. For $r>0$ the integer count is then at most $\lfloor(X-1)/r\rfloor$. Taking arbitrarily large $r$ gives zero upper Banach density. Occurrences of $k$ are among the visits for $q=1,K=k$ by choosing numerator zero.

For (3a), put $L=\lfloor\log_2 X\rfloor$. If $L<C$, use $V(s,X)\le X$. Otherwise $L\ge C\ge8g+5\ge45$. Take
$$
 w=L+\lfloor L/10\rfloor,\qquad e=g-1+\lfloor3(w-1)/4\rfloor,\qquad d=L-e .
$$
For $j\ge1$ we have $F_{j+4}=5F_j+3F_{j-1}\le8F_j$. Checking $1\le j\le4$ and using steps of four gives $F_w\le2^{\lfloor3(w-1)/4\rfloor}$. Also $(2K+5)q\le2^{g-1}$, so $T_w\le2^e$. 
The bounds on $g$ and $w$ give $d\ge L/20+19/8$, so $d\ge5$ and $L+47\le20d$. Induction from $d=5$ gives $20d\le 2^{d+1}+46$. Consequently
$$
 (L+1)T_w\le 2^{d+1+e}\le2X.
$$
We have $14(L+1)\le13(w+1)$ by the choice of $w$, and $64w\le128L\le2^L\le X$ by induction from $L=45$. With $N=\lceil X/(w+1)\rceil$, we obtain
$$
 896(L+1)N\le832(w+1)N\le832(X+w)\le845X.
$$
Use (2) to bound $(L+1)V(s,X)$ by $(2+845C/896)X\le CX$ since $C\ge45$. For (3b) take the least admissible $g$, so $C\ll_q1+\log(K+1)$. The same asymptotic estimate holds for real $K\ge0$ by rounding up.

## Appendix. The periodic-pair lemma

**Lemma 3.** Let $v,b$ be periodic rational sequences on $\mathbb Z$ satisfying (5) and $b_i+i v_i\in\mathbb Z$ for every $i$. Then both vanish.

**Periods and denominators.** For given $v$, a periodic solution $b$ is unique. The difference $f$ of two solutions is periodic with $Lf=0$. At a maximum of $|f|$, the identity $3f_i=f_{i-2}+f_{i+2}$ forces that maximum to vanish. Hence every period of $v$ also fixes $b$. Let $m$ be the least positive period of $v$ and $D$ its least positive common denominator. Comparing integrality at $i$ and $i+m$ gives $D\mid m$. Conversely, $m\mid t$ whenever $P^t\equiv I\bmod D$, because $z_i=D(v_i,v_{i+1})^{\mathsf T}$ evolves by $P$ modulo $D$ and the representatives are fixed by (5).

Assume $v$ is nonzero and choose such a pair with $D$ least. Then $D>1$. For a prime $p>5$, put $J=2P-I$, so $J^2=5I$. Modulo $p$,
$$
 2P^p-I=J^p=5^{(p-1)/2}J=\pm J
$$
by the binomial theorem and Fermat's little theorem. Thus $P^p$ equals $P$ or $I-P=-P^{-1}$ modulo $p$. Available exponents giving the identity are respectively $p-1$ and $2(p+1)$. Directly, $P^3,P^8,P^{20}$ give the identity modulo $2,3,5$, respectively. An exponent $t$ for $p$ gives $tp^{e-1}$ for $p^e$, by raising $I+p^j M$ to the $p$th power successively.

If the largest prime divisor $p$ of $D$ exceeded five and $p^e$ divided $D$ exactly, the least common multiple of these prime-power exponents would contain at most $p^{e-1}$. Indeed, smaller odd primes $\ell>5$ satisfy $\ell+1<p$, and the three small-prime exponents supply no factor $p$. This contradicts $D\mid m$ and divisibility of that common multiple by $m$. Write $D=2^\alpha3^\beta5^\gamma$. Comparing powers of two and three in the available exponents $3\cdot2^{\alpha-1}$, $8\cdot3^{\beta-1}$, $4\cdot5^\gamma$ for the factors present gives $\alpha\le3$ and $\beta\le1$. In particular
$$
 D=B_0 5^\gamma,\qquad B_0\mid24,\qquad m\mid24\cdot5^\gamma.
$$

**Descent at five.** Suppose $\gamma\ge1$ and $D>5$. Set $d=D/5$, $T=24\cdot5^{\gamma-1}$. The same prime-power bounds give $P^T\equiv I\bmod d$ and $d\mid T$. Yet $T$ is not a period, since $D\nmid T$. Write
$$
 P^T=I+dR.
$$
The integer matrix $R$ is a linear combination of $I,P$ by the formula for $P^T$. Its trace is zero modulo five. For $\gamma\ge2$ this follows from $\det P^T=1$, which gives $\operatorname{tr} R=-d\det R$. For $\gamma=1$, $T=24$, $5\nmid d$ and $\operatorname{tr}(P^{24}-I)=103680$. Thus modulo five, $R$ is a scalar multiple of $2P-I$. In particular $R^2\equiv0\bmod5$, and its image lies in the line spanned by $(1,3)^{\mathsf T}$.

For each $i$, $Rz_i$ is nonzero modulo five. Otherwise $z_{i+T}\equiv z_i\bmod D$ and invertibility of $P$ propagates this equality of states to every index. The first coordinate of $Rz_i$ is therefore nonzero modulo five. As $(dR)^2\equiv0\bmod D$, for some $\delta_i\in\{1,2,3,4\}$ we have
$$
 v_{i+jT}=\{v_i+j\delta_i/5\}\qquad(0\le j\le4).
$$
These five values are the numbers $(\{5v_i\}+k)/5$, $0\le k\le4$, in some order. Define
$$
 v'_i=\sum_{j=0}^4 v_{i+jT}-2=\{5v_i\},\qquad
 b'_i=\sum_{j=0}^4 b_{i+jT}-6.
$$
The new pair is periodic and satisfies (5). The subtracted constants satisfy $6=2\cdot2+2$. Moreover,
$$
 \sum_{j=0}^4 jv_{i+jT}\equiv10v_i+6\delta_i\pmod1
$$
because $\sum j=10$ and $\sum j^2=30$. Multiplication by $T$ makes this sum integral since $D\mid10T$. Summing $b_{i+jT}+(i+jT)v_{i+jT}$ now gives $b'_i+i v'_i\in\mathbb Z$. Finally $N v'_i$ is integral for all $i$ exactly when $D\mid5N$. The least denominator is $d>1$, contradicting minimality.

**The two remaining cases.** We have $D\mid24$ or $D=5$. Use the corresponding row of the table. The last column gives the upper triangular entries of the symmetric matrix $P^t-I$.

| Case | $Q$ | $t$ | $R_0$ | Entries |
|---|---:|---:|---:|---|
| $D\mid24$ | 24 | 24 | 24 | 28656, 46368, 75024 |
| $D=5$ | 5 | 20 | 55 | 4180, 6765, 10945 |

In each case $Q\mid t$ and every displayed entry is divisible by both $Q$ and $R_0$. Hence $t$ fixes both sequences. Set $r_i=Qv_i$, $u_i=b_i+i v_i$ and $(x,y)=(r_0,r_1)$. For $n\ge2$, divide $r_{n-2}+r_{n-1}$ by $Q$ to obtain quotient $e_n$ and remainder $r_n$. Substitution into (5) gives
$$
 u_n=u_{n-2}+u_{n-1}-ne_n,\qquad
 (u_t-u_0,u_{t+1}-u_1)=(t/Q)(x,y).
$$
For fixed $x,y$, changing the integer initial state of $u$ changes the left side of the second identity by $(P^t-I)$ times the change of state. Modulo $R_0$ we can therefore test this identity from the trial state $(0,0)$. The following complete integer certificate checks the $24^2+5^2=601$ possible initial pairs. The numbers passing the first coordinate alone are 28 and 1.

~~~python
for Q, t, R, first in [(24, 24, 24, 28), (5, 20, 55, 1)]:
    hits, survivors = 0, []
    for x in range(Q):
        for y in range(Q):
            a, b, u, v = x, y, 0, 0
            for n in range(2, t + 2):
                e, r = divmod(a + b, Q)
                a, b, u, v = b, r, v, u + v - n * e
            assert (a, b) == (x, y)
            if (u - (t // Q) * x) % R == 0:
                hits += 1
                if (v - (t // Q) * y) % R == 0:
                    survivors.append((x, y))
    assert hits == first and survivors == [(0, 0)]
~~~

The surviving pair forces $v=0$, whence $b=0$ by uniqueness. This proves Lemma 3.

## Correspondence with the Lean statements

The sequence is `CarryBridge.seq` with initial conditions and recurrence in [CarryBridge.lean](CarryBridge.lean). The predicate `ReturnWindow.Near` in [ReturnDefs.lean](ReturnDefs.lean) uses the absolute index even in a translated interval. The inclusive left endpoint is permitted by `liftRefined` in [ReturnLiftRefined.lean](ReturnLiftRefined.lean). In the namespace `ReturnWindow`, [ReturnMain.lean](ReturnMain.lean) proves `widthBound` for the rescaled recurrence and gives `localCount` and `uniformCount` for increasing lists of distinct hits. Its `cutoff` is $T_w$ and its `cap` is $C$. [VisitCount.lean](VisitCount.lean) filters the entire translated interval. In [Solution.lean](Solution.lean), `translatedBound` is (2), using natural division $(X+w)/(w+1)$ for the ceiling. The theorems `gridSparsity` and `valueSparsity` give the integer formulations
$$
 \forall r\in\mathbb N\ \exists X_0\ \forall X\ge X_0\ \forall s\in\mathbb N,
 \qquad r\,N(s,X)<X,
$$
with $N$ respectively the grid count and the count of a prescribed value. The common threshold in [ReturnDensity.lean](ReturnDensity.lean) precedes the choice of starting index. The statement windowBound is (1), and logBound is (3a). Formula (3b) is an informal consequence of (2). The proof above uses rational slopes for readability. The source files work with integer numerators and the scaled intercept $D a_i-i(Dv_i)$. The terminal congruences in [CarryEnd.lean](CarryEnd.lean) use Fibonacci-weighted sums of the carries, obtained by expanding the recursion for $u$ above.

## Related work and limits

Leroy Quet suggested the sequence. Franklin T. Adams-Watters contributed the [OEIS entry A096535](https://oeis.org/A096535/internal) in 2004. Klaus Brockhaus posed the three conjectures in 2006. The first asks whether every nonnegative integer occurs infinitely often. The [formal conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/96535.lean#L64) has this same target.

The [Left to Solve working notes](https://lefttosolve.com/p/OeisA96535.conjecture/agent.txt) include an argument by @Antamansid dated 7 December 2026 on bounded adjacent pairs. It bounds positions where both consecutive terms are small. Here a single visit suffices. No bound on its neighbour is assumed. The working notes also discuss nonperiodicity of the carry sequence. We make no priority claim for that conclusion, the period estimates, the denominator descent, or the grid estimates. The two Lean developments do not share imported project code.

Upper counts cannot establish that any given value returns. We have no resolution of the three Brockhaus conjectures and no evidence of human peer review.

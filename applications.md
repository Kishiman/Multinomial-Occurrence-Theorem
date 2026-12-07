# Candidate applications of the Multinomial Occurrence Theorem

Working notes: directions in which the theorems of §1 can be pushed to produce
identities beyond the Bernoulli / Lucas applications already in §2 of the draft.

Every formula below has been checked numerically (exact rational arithmetic,
`fractions.Fraction`) over the ranges stated. "Classical" / "needs a literature
check" labels are my assessment, not a settled result — the novelty claims are
the ones to verify before publishing.

---

## 0. The Reciprocal Corollary — now in the draft, as theory

`Man(n,α)` is the coefficient extractor of a reciprocal power series:

$$\sum_{n\ge0} Man(n,\alpha)\,x^n=\frac{1}{1-A(x)},\qquad A(x)=\sum_{i\ge1}\alpha_i x^i.$$

So **any** sequence whose generating function is a reciprocal is in range, and the
`OS(n)` form of the Manaian converts each one into a partition-indexed multinomial
identity. Worth stating once as a corollary, in both an OGF and an EGF version:

- **OGF form.** If $C(x)=\sum c_n x^n$ with $c_0=1$ and $1/C(x)=1-A(x)$, then
  $c_n=Man(n,\alpha)$.
- **EGF form.** If $A(x)=\sum_{n\ge0}a_n x^n/n!$ with $a_0=1$ and
  $1/A(x)=\sum_{n\ge0}b_n x^n/n!$, then $b_n=n!\cdot Man(n,\alpha)$ with
  $\alpha_i=-a_i/i!$.

The Bernoulli application of §2 is exactly the EGF form with $a_i=1/(i+1)$.
Everything in §§1–3 below is an instance; §§5–7 are different in kind.

**As written into the draft.** This sits in the theory section, not the
applications, because it depends only on the Manaian definition: a reminder of
what the reciprocal of a formal power series is (with the invertibility
criterion and the coefficientwise inversion recursion, cited to Niven), then
the generating-function proposition and the two-form reciprocal proposition.
The inversion recursion is itself the Manaian recurrence with
$\alpha_i=-c_i$, which is worth pointing out there and is what makes the
propositions look inevitable rather than clever.

Two structural consequences worth a paragraph each:

- **Free dual identities.** The correspondence $\alpha\leftrightarrow c$ is
  invertible ($A=1-1/C$), so every application yields a second identity by
  reading it backwards. The Bernoulli dual is $\sum_k\binom{n+1}{k}B_k=0$; the
  partition dual is the pentagonal number theorem itself.
- **Change of monoid (sequel material).** Nothing in the proof of Theorem 1 uses
  that compositions live in $(\mathbb{N},+)$. Over $(\mathbb{N},\times)$ with
  ordered factorisations, `Man` becomes the reciprocal of a Dirichlet series and
  $1/\zeta$ gives the Möbius function. The whole framework lifts to any graded
  monoid.

---

## 1. Partition numbers (now in the draft, and formalized in Lean)

Euler's pentagonal recurrence *is* a linear homogeneous recurrence of infinite
order. With

$$\alpha_i=\begin{cases}(-1)^{j-1}& i=\tfrac{j(3j-1)}{2}\ \text{or}\ \tfrac{j(3j+1)}{2},\ j\ge1\\ 0&\text{otherwise}\end{cases}$$

the infinite-order homogeneous theorem gives $p(n)=Man(n,\alpha)$, and the
occurrence-set lemma gives

$$p(n)=\sum_{o\in OS(n)}\binom{\sum o}{o}\prod_k\alpha_k^{o_k}$$

— $p(n)$ as a signed multinomial sum over partitions of $n$ into generalised
pentagonal parts, the sign being $(-1)^{\#\{\text{parts of even pentagonal index}\}}$.

Worked check, $n=5$: parts from $\{1,2,5\}$ give
$1\cdot1+4\cdot1+3\cdot1+1\cdot(-1)=7=p(5)$.

Verified to $n=14$, and now proved in Lean: `partCount_eq_man` (`p(n) = Man(n, α)`),
`partCount_eq_sum_partitions` (the occurrence-set form) and `prod_map_pentCoeff` (the
sign), with `card_partition_five` re-deriving the $n=5$ check above. The missing Mathlib
link, that $\sum p(n)x^n$ is the reciprocal of $\prod(1-x^m)$, is `partSeries_mul_pentagonalSeries`.

**Status:** the pentagonal recurrence is classical; the
multinomial-occurrence closed form in this shape needs a literature check, but
either way it is the application that puts an unrestricted partition function
inside the framework, which no finite-order treatment reaches.

---

## 2. Overpartitions — same trick, squares instead of pentagons — now added to the draft

From $\prod_{n\ge1}\frac{1-q^n}{1+q^n}=1+2\sum_{k\ge1}(-1)^kq^{k^2}$:

$$\alpha_{k^2}=2(-1)^{k+1},\qquad \alpha_i=0\ \text{otherwise}\ \Longrightarrow\ \overline p(n)=Man(n,\alpha)$$

so $\overline p(n)$ is a signed sum over partitions of $n$ **into squares**, with
weights $2^{\#\text{parts}}$ alongside the multinomial.

Verified: $1,2,4,8,14,24,40,64,100,154,232,344,504,728,1040$.

Generalises: every theta-reciprocal / eta-quotient whose reciprocal is *sparse*
yields one of these. That is a subsection, not a single example.

**As written into the draft.** A subsection *Overpartitions: sums over squares*
right after the partition addition formula. It goes through the ordinary form
of the reciprocal proposition, using Gauss's identity, so the recurrence is
never written down. The sign turned out simpler than for $p(n)$: $k^2$ is even
exactly when $k$ is, so

$$\overline p(n)=\sum_{o}\binom{\sum o}{o}\,2^{\sum o}\,(-1)^{\#\text{even parts}}$$

over the partitions of $n$ into squares. Worked case $n=9$:
$2+24-384+512=154$. Length of the expansion: $16$ terms at $n=24$ and $27$ at
$n=30$, against $p(n)=1575$ and $5604$. It closes with one paragraph on the
generalisation to sparse reciprocals (Euler, Gauss, Jacobi products) rather
than a separate subsection. Cited: Corteel–Lovejoy (2004) for overpartitions,
Andrews ch. 2 for Gauss. Checked exactly to $n=30$, the addition formula too
for $n,m\le14$. Not in Lean; the formal verification section lists it among
the numerically checked results.

---

## 3. The Bernoulli siblings (EGF reciprocals) — now added to the draft

The Bernoulli derivation is "$\alpha_i=-1/(i+1)!$". Changing $\alpha$ costs
nothing and each row below is a different named sequence (all verified to
$n=14$):

| sequence | $\alpha_i$ | values produced |
|---|---|---|
| secant / Euler zigzag, $\sec x$ | $(-1)^{i/2+1}/i!$, $i$ even | $1,1,5,61,1385,50521,2702765,\dots$ |
| $\operatorname{sech}x$, Euler numbers | $-1/i!$, $i$ even | $1,-1,5,-61,1385,-50521,\dots$ |
| Fubini / ordered Bell | $1/i!$ | $1,1,3,13,75,541,4683,47293,\dots$ |
| Gregory / Cauchy numbers, $x/\ln(1+x)$ | $(-1)^{i+1}/(i+1)$ | $1,\tfrac12,-\tfrac1{12},\tfrac1{24},-\tfrac{19}{720},\tfrac3{160},\dots$ |
| tangent numbers, $\tan x$ | $\sec$ row **plus Theorem 4** with $g_n=\frac{(-1)^{(n-1)/2}}{n!}$ ($n$ odd) | $1,2,16,272,7936,353792,\dots$ |

Two notes:

- **The tangent numbers are the best advertisement for Theorem 4**, which is
  currently proved in §1 and then never used. Half a page fixes that: $\tan$ is
  $\sin$ against the reciprocal of $\cos$, i.e. precisely the non-homogeneous
  shape $u(n)=g_n+\sum\alpha_iu(n-i)$, and the closed form
  $u(n)=u_0Man(n,\alpha)+\sum_{m=0}^{n-1}g_{n-m}Man(m,\alpha)$ was verified to
  reproduce the tangent numbers exactly.
- **Gregory/Cauchy is the prettiest sibling**: the same shape as Bernoulli with
  $\frac{1}{(i+1)!}$ replaced by $\frac{1}{i+1}$, so the two can be displayed
  side by side.

Fubini is **classical** and belongs in the paper as a validation example (its
composition formula is textbook). The others are known sequences but their
occurrence-set forms are worth a literature check.

**As written into the draft.** The subsection states the mechanism as two
propositions rather than working the five cases separately:

- $\sum_{n\ge0}Man(n,\alpha)x^n=\frac{1}{1-A(x)}$ as formal power series
  (proved by checking $(1-A)C=1$ coefficientwise against the recurrence), and
- the reciprocal proposition in both an ordinary and an exponential form,
  which re-derives the draft's own Bernoulli identity and the partition
  identity in one substitution each.

Two refinements found while writing it up, both verified:

- **The secant and Euler expansions collapse by half.** Only even parts lie in
  the support of $\alpha$, so $Man(n,\alpha)=0$ at odd $n$, and halving every
  part is a bijection from the partitions of $2m$ into even parts onto the
  partitions of $m$ that preserves the multinomial. Hence
  $S_{2m}=(2m)!\,Man(m,\beta)$ with $\beta_j=\frac{(-1)^{j+1}}{(2j)!}$, and
  $E_{2m}=(2m)!\,Man(m,\beta)$ with $\beta_j=\frac{-1}{(2j)!}$ — exactly the
  shape of the Bernoulli identity. Checked to $m=10$.
- **The tangent form collapses the same way**, giving
  $T_{2r+1}=(2r+1)!\sum_{l=0}^{r}\frac{(-1)^{r-l}}{(2(r-l)+1)!}Man(l,\beta)$
  with the secant $\beta$. Checked to $r=6$.

The support of $\alpha$ also controls the length of the expansion: $p(n)$ terms
for Bernoulli, Fubini and Gregory against $p(n/2)$ for secant and Euler ($77$
instead of $1575$ at $n=24$). That is a point for the Complexity section, and
it is the figure the subsection carries.

---

## 4. $k$-bonacci: the literal generalisation of the Lucas observation — now added to the draft

`OS(n,p)` is defined in §1 but only ever used at $p=2$. One line:

$$Man(n,(1,\dots,1)_p)=\sum_{o\in OS(n,p)}\binom{\sum o}{o}$$

is the closed form of the $p$-step Fibonacci numbers; Lucas's
$\sum_k\binom{n-1-k}{k}$ is the case $p=2$. Tribonacci, tetranacci, Padovan
$(0,1,1)$, Narayana $(1,0,1)$ and Perrin follow by substitution.

This is the subsection a reader expects immediately after the Fibonacci line and
it is not there. **Classical** individually, but it is the cheapest way to show
the machinery is not secretly about second-order recurrences.

**As written into the draft.** A second subsection of the constant-coefficient
section, *Recursive Series of $p^{th}$ order*, after the second-order one:

- **The Manaian of order $p$** as a sum over the free entries $o_2,\dots,o_p$
  only, since $o_1=n-\sum_{k\ge2}k\,o_k$. Written with the section's own
  multinomial abbreviation, it is
  $\sum\binom{n-\sum(k-1)o_k}{o_2,\dots,o_p}\alpha_1^{o_1}\prod\alpha_k^{o_k}$,
  and at $p=2$ it is the existing $\sum_k\binom{n-k}{k}$.
- **$p$-bonacci** (the notes' $k$-bonacci, renamed because $p$ is the order):
  $F^{(p)}(n)=Man(n-p+1,(1,\dots,1))$, from Theorem 1 with one non-zero
  initial value. A worked check reuses the $n=4$ table: drop row "4" to get
  tribonacci $7$, keep every row to get tetranacci $8=2^3$. Also the
  finite-order addition formula, with $Man(6,(1,1,1))=24$ at $n=m=3$.
- **Narayana** $=Man(n,(1,0,1))=\sum_k\binom{n-2k}{k}$, **Padovan**
  $=Man(n+2,(0,1,1))=\sum_{2a+3b=n+2}\binom{a+b}{a}$, and **Perrin**
  $=3M(n-3)+2M(n-2)$ through Theorem 1. Perrin is the order-3 example with two
  non-zero initial values. It is cross-referenced to Girard–Waring as power
  sums of $X^3-X-1$: $R(n)=n\sum_{2a+3b=n}\frac{1}{a+b}\binom{a+b}{a}$.
- A summary table (`table-order-p`). Theorem 1 got the label
  `theorem-finite-homogeneous` so the subsection can cite it.

Checked: $p$-bonacci for $p=2..6$ and $n\le40$, including the closed form for
$m\le24$; the addition formula for $p=2..5$ and $n,m\le14$; Narayana, Padovan
and Perrin to $n=40$; Perrin's Girard–Waring form to $n=39$.

**In Lean (§12, `section PBonacci`):** `pbonacci_eq_man`,
`pbonacci_eq_sum_partitions` (the $OS(n,p)$ form), `pbonacci_compositions`
($2^{m-1}$ for $m\le p$), `pbonacci_add`, `tribonacci_four`, `tribonacci_six`.
All build, and all are in `AxiomAudit.lean` with only the standard three
axioms. `pbonacci_eq_man` is proved by direct strong induction, not through
Theorem 1. Still only numerically checked: the free-entry reindexing
($o_1$ eliminated).

**Also in Lean (§12, `section ThirdOrder`):** `narayana_eq_man`,
`narayana_closed`, `man_zero_one_one`, `padovan_eq_man`, `padovan_closed`,
`perrin_eq_man` (through Theorem 1), `perrin_eq_power_sum`, and `perrin_closed`
(the Girard–Waring form, proved from `perrin_eq_man`).

---

## 5. Symmetric functions and Girard–Waring — now added to the draft

The highest-value item, because it reorganises most of §2 into corollaries.
Since $1-\sum_{k=1}^p\alpha_kx^k=\prod_{i=1}^p(1-a_ix)$ when
$\alpha_k=(-1)^{k-1}e_k(a_1,\dots,a_p)$:

$$h_n(a_1,\dots,a_p)=\sum_{o\in OS(n,p)}\binom{\sum o}{o}\prod_{k=1}^p\big((-1)^{k-1}e_k\big)^{o_k}$$

i.e. **the Manaian is the complete homogeneous symmetric polynomial written in
the elementary ones**. Verified for $p=4$ with rational $a_i$, $n\le10$. The
draft's $\frac{a^{n+1}-b^{n+1}}{a-b}$ identity is its $p=2$ shadow.

The $V_n$ companion generalises in the same breath to **Girard–Waring / Newton**:

$$p_n=\sum_{i}a_i^n=n\sum_{o\in OS(n,p)}\frac{1}{\sum o}\binom{\sum o}{o}\prod_k\big((-1)^{k-1}e_k\big)^{o_k}$$

verified for $p=4$, $1\le n\le10$ — and the draft's
$V_n=n\sum_k\frac{(-1)^k}{n-k}\binom{n-k}{k}p^{n-2k}q^k$ is exactly its $p=2$
case. Stating both means the Lucas results stop being isolated curiosities.

Specialisations to print as named identities (all verified):

- $a=e^{i\theta},b=e^{-i\theta}$:
  $\sum_k(-1)^k\binom{n-k}{k}(2\cos\theta)^{n-2k}=\frac{\sin(n+1)\theta}{\sin\theta}$,
  and the $V$ version $=2\cos n\theta$ — **Chebyshev $U_n$ and $T_n$**; hence
  Fibonacci, Lucas and Pell polynomials by $p=x$.
- $a=q,\ b=1$: $\sum_k(-1)^k\binom{n-k}{k}(q+1)^{n-2k}q^k=[n+1]_q$ — a
  **$q$-integer** as a binomial sum (checked for $q=2,3,5,-2$, $n\le11$).
- $(p,q)=(1,-2)$: $\sum_k\binom{n-k}{k}2^k=\frac{2^{n+1}+(-1)^n}{3}$
  (Jacobsthal), the same way the double-root case gave
  $\sum_k(-1)^k\binom{n-k}{k}2^{n-2k}=n+1$.

**Classical** (the $h$–$e$ expansion and Girard–Waring both are), so these go in
as validation — which is their value: they show the framework reproduces known
hard results, which is what licenses the novel ones.

**As written into the draft.** The subsection derives $h_n=Man(n,\alpha)$ with
$\alpha_k=(-1)^{k-1}e_k$ in one step from the reciprocal proposition, since
$\sum h_nx^n$ and $\prod(1-a_ix)$ are reciprocal by definition, then expands it
with the occurrence-set lemma. Power sums need one tool the paper did not have,
the formal logarithm; with it, $[x^n]A(x)^m$ is a sum over the paths of
`PATH(n,p)` of length $m$, so grouping by occurrence — the paper's own counting
lemma, refined by length — gives Girard–Waring with the extra weight
$1/\sum o$. Power sums are written $\pi_n$ there: $p$ is the order and $p(n)$
is already the partition function.

Two things this unification buys, both stated in the draft:

- **It explains the $\frac{n}{n-k}$ in the existing $V_n$ identity.** At $p=2$,
  $o_2=k$ forces $o_1=n-2k$ and $\sum o=n-k$, so that coefficient is the weight
  $n/\sum o$ and $n-k$ is just the number of parts. Verified to reduce to the
  draft's own formula exactly, for $(a+b,ab)=(3,2)$, $n\le11$.
- **It shows the machinery is not about $p=2$.** The table's last row is order
  3: the tribonacci numbers are $h_n$ at the roots of $X^3-X^2-X-1$
  ($\alpha=(1,1,1)$) and their companion power sums $1,3,7,11,21,39$ come from
  the same formula over $OS(n,3)$. Checked exactly (integer arithmetic, via the
  Newton recurrence for $\pi_n$) to $n=16$.

---

## 6. The addition formula — all three cases now in the draft

The §3 lemma
$Man(n+m)=Man(n)Man(m)+\sum_{i,j}\alpha_{i+j}Man(n-i)Man(m-j)$
is an identity generator, not only a doubling algorithm. Specialising $\alpha$:

- $\alpha=(1,1)$: $F_{n+m+1}=F_{n+1}F_{m+1}+F_nF_m$ (Honsberger) — a one-line
  sanity check.
- $\alpha_i=-\frac{1}{(i+1)!}$: a **bilinear Bernoulli identity**, verified for
  all $n,m\le8$:

$$\frac{B_{n+m}}{(n+m)!}=\frac{B_n}{n!}\cdot\frac{B_m}{m!}-\sum_{i=1}^{n}\sum_{j=1}^{m}\frac{1}{(i+j+1)!}\cdot\frac{B_{n-i}}{(n-i)!}\cdot\frac{B_{m-j}}{(m-j)!}$$

- pentagonal $\alpha$: a **two-index addition formula for $p(n)$**, verified for
  all $n,m\le11$, which also computes $p(n)$ by index doubling — a concrete
  payoff for the complexity section.

**These three are the most likely to be new as stated**, since the addition
formula is original to the paper and nobody has specialised it to Bernoulli or
to $p(n)$. Euler-type Bernoulli convolution identities do exist, so the second
one needs positioning against them before any novelty claim.

**As written into the draft (Bernoulli only).** Reindexed with $r=n-i$,
$s=m-j$ so that no Bernoulli number carries a shifted index:

$$\frac{B_{n+m}}{(n+m)!}=\frac{B_n}{n!}\frac{B_m}{m!}-\sum_{r=0}^{n-1}\sum_{s=0}^{m-1}\frac{B_rB_s}{(n+m-r-s+1)!\,r!\,s!}$$

valid for all $n,m\ge0$ (degenerate when either is $0$), with the $m=n$ case
recorded as a duplication formula whose right-hand side uses only indices
$\le n$ — so the index doubles per application, matching what the Complexity
section gets for the Manaian itself. Worked case $n=m=2$ gives $B_4=-1/30$.
Verified for all $n,m\le8$ in three equivalent forms.

**The Fibonacci case.** At order 2 the double sum collapses to a single term,
because the finite-order index set is $i,j\ge1$ with $i+j\le2$. So every
second-order sequence satisfies
$Man(n+m)=Man(n)Man(m)+\alpha_2Man(n-1)Man(m-1)$, and at $\alpha=(1,1)$ that
is Honsberger: $F_{n+m+1}=F_{n+1}F_{m+1}+F_nF_m$, with $m=n$ giving
$F_{2n+1}=F_{n+1}^2+F_n^2$. Checked for all $n,m\le13$.

**The partition case.** $p(n+m)=p(n)p(m)+\sum_{i,j}\alpha_{i+j}p(n-i)p(m-j)$
with the pentagonal $\alpha$, so only pairs whose sum $i+j$ is generalized
pentagonal contribute — of $nm$ pairs, those with
$i+j\in\{1,2,5,7,12,15,\dots\}$. Worked case $n=m=3$: $9+4-1-1=11=p(6)$.
Checked for all $n,m\le14$. The $m=n$ case reaches $p(2n)$ from the first $n$
values in one bilinear step.

---

## 7. Theorem 5 beyond Bernoulli, including an honest failure — now added to the draft

*As written into the draft:* a new proposition (`proposition-class-sum`)
follows Theorem 5's proof: without invariance the paths still group by
occurrence vector, giving $u(n)=u_0\sum_{o}F^{\Sigma}(o)$ with class sums
$F^{\Sigma}$; if $F^{PATH}=G(occ(k))\cdot H(k)$ the class sum is $G(o)c(o)$,
and $H\equiv1$ gives back the occurrence-set form. The draft says plainly
that this is a regrouping; the content is in evaluating $c(o)$. Three
subsections then close the variable-coefficient section:

- **Bell** — path form $Bell(n)=n!\sum_k\prod_i 1/((k_i-1)!(n-s_{i-1}))$;
  $(1,2)\mapsto1$, $(2,1)\mapsto2$ breaks invariance, and forcing the OS form
  gives 4 or 6 instead of $Bell(3)=5$. Class sums are evaluated by a bijection
  (blocks listed by decreasing largest element), recovering
  $\sum_o n!/\prod_j (j!)^{o_j}o_j!$; table at $n=4$; contrast with Fubini.
- **Hermite** — $c(o)=S(n,m)$ counts matchings of $m$ pairs, giving the
  classical explicit formula; check at $H_4$.
- **Legendre** — $c(o)=T(n,m)$ has no combinatorial reading; evaluated by the
  first-step recurrence, verified against $2^{-n}\binom nm\binom{2n-2m}n$;
  check at $P_4$.

The general "partial invariance" criterion is **not** offered: the draft says
each class sum was found by its own argument. Numerically verified (exact
rationals): Bell path and class sums to $n=12$, Hermite and Legendre class
sums to $n=15$.

*In Lean* (§13 `ClassSums`): `thm_variable_coefficients_class`,
`bell_eq_sum_paths`, `bell_not_invariant`, `bell_eq_sum_os`,
`hermite_explicit`, `legendre_explicit`. Not in Lean: the bijections with set
partitions and matchings (the class sums are evaluated by the first-step
recurrence instead) and the telescoped shape of the Bell path form.

Theorem 5 currently has exactly one application. Two more:

- **Orthogonal polynomials.** Hermite $H_n=2xH_{n-1}-2(n-1)H_{n-2}$ and Legendre
  $nP_n=(2n-1)xP_{n-1}-(n-1)P_{n-2}$ both fit $u(n)=\sum_kF(n,k)u_{n-k}$ with
  genuinely $n$-dependent $F$. Their $F^{PATH}$ is **not** permutation
  invariant, so they land on the path form only, and recovering the known
  Hermite closed form from it means summing over interleavings. That suggests a
  refinement worth proving: a **partial invariance** criterion, where
  $F^{PATH}(k)$ factors into a multiset-dependent part and a partial-sum-dependent
  part whose sum is computable in closed form. Theorem-level contribution, not
  just an application.
- **Bell numbers** $B_n=\sum_{j\ge1}\binom{n-1}{j-1}B_{n-j}$: here
  $F(n,j)=\binom{n-1}{j-1}$, the factorials are off by one and do **not**
  telescope, so permutation invariance genuinely fails and the path form is the
  final answer. Worth a short remark: the invariance hypothesis of Theorem 5
  currently has no example showing it has teeth.

---

## Priority

If only three go into §2 as it stands:

1. **Partition numbers** (§1) — the genuinely striking one. *Done: added to the draft.*
2. **$\tan$ via Theorem 4** (§3) — because Theorem 4 is otherwise unused.
   *Done: the whole of §3 is in the draft, $\tan$ included.*
3. **$h_n/e_k$ and Girard–Waring** (§5) — because it makes the existing Lucas
   results instances of a theorem rather than a list. *Done: added to the
   draft, with the reciprocal corollary moved into the theory section where it
   belongs.*

The **Bernoulli addition formula** (§6) is the highest-novelty item but needs the
literature check first. *Done: added to the draft.*

---

## Draft structure as it now stands

Reorganised so that the original paper and the reciprocal-dependent material are
separate, and so that the addition lemma precedes every use of it:

1. **Multinomial Occurrence Theorem** — the Manaian, the expansion lemmas, the
   five theorems.
2. **Complexity** — moved ahead of the applications, so the addition lemma is
   available to all three of its specialisations.
3. **Applications of constant coefficients** — *Recursive series of the 2nd
   order*, with Fibonacci, the order-2 addition formula, the Lucas sequences,
   the characteristic polynomial and the Lucas examples as subsubsections; then
   *Recursive series of $p^{th}$ order*, with the order-$p$ Manaian,
   $p$-bonacci, and Narayana / Padovan / Perrin.
4. **Applications of variable coefficients** — Bernoulli numbers and their
   addition formula; Bell numbers, Hermite and Legendre polynomials through the
   class-sum proposition, which sits after Theorem 5 in §1.
5. **The reciprocal method** — the reciprocal definition and the two
   propositions, the partition function and its addition formula, the reciprocal
   family, secant and Euler, tangent, Fubini, Gregory, expansion lengths, and
   symmetric functions with Girard–Waring.
6. **Formal verification.**

The propositions moved out of the theory section and into §5: they are what the
section is about, and keeping them there makes the authorship division in the
abstract match the section division. The partition function and the symmetric
functions moved into §5 for the same reason — the latter has no choice, since it
derives $h_n=Man(n,\alpha)$ from the reciprocal proposition.

**Verification status is now stated explicitly in the paper.** The formal
verification section previously opened by claiming the statements of the paper
were formalized; that is no longer true of the added material, so it now names
what Lean covers and lists separately what is only checked numerically: the
reciprocal definition and propositions, the overpartition identity, the five
reciprocal-family identities, the symmetric-function and Girard–Waring
identities with their Chebyshev and $q$-integer specialisations, and the $U_n$
addition formula (a one-line substitution, but not stated in Lean). The three
addition-formula specialisations — order 2/Honsberger, Bernoulli
(`bernoulli_add`) and partitions (`partCount_add`) — are in the formalized
list. The closing claim "Nothing stated in this paper is left to the prose"
was false once the reciprocal material arrived and has been replaced by
"What is not formalized is exactly the list given above."

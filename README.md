# Multinomial Occurrence Theorem

[![DOI](https://zenodo.org/badge/github/811590867.svg)](https://doi.org/10.5281/zenodo.24694109)
[![CI](https://github.com/Kishiman/Multinomial-Occurrence-Theorem/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Kishiman/Multinomial-Occurrence-Theorem/actions/workflows/lean_action_ci.yml)

Paper and Lean 4 formalization for *Multinomial occurrence theorem for linear recursive
sequences*, by Fares Manai.

The paper introduces the **Manaian** `Man(n, α)`, a purely recursive function of a
coefficient sequence, and uses it to express linear recursive sequences —
homogeneous and non-homogeneous, of finite and of infinite order, and with variable
coefficients — in terms of multinomials over occurrence sets. New identities for the
Bernoulli numbers, for the partition function and for the Lucas sequences of the first and
second kind follow.

## Contents

| Path | What it is |
| --- | --- |
| `draft.tex` | the paper (LaTeX source) |
| `draft-fixes.csv` | every editorial fix applied to the draft, with the previous text and the problem it had |
| `MOS/MultinomialOccurrence.lean` | the Lean 4 / Mathlib formalization |
| `AxiomAudit.lean` | `#print axioms` check for the main results; run it to reproduce the claims below |
| `axioms.log` | output of that check, as committed |
| `.zenodo.json`, `CITATION.cff` | deposit and citation metadata |
| `MOS.lean` | library root |
| `code/occurence_set.py` | occurrence-set helper script |
| `legacy/` | earlier LaTeX drafts, kept for history |

`draft.tex` carries inline `% [FIX n]` comments recording, for each correction, the
problem and the text it replaced. They are LaTeX comments and do not render.

## Building the formalization

Requires [elan](https://github.com/leanprover/elan); it installs the pinned toolchain
automatically from `lean-toolchain`.

```sh
lake exe cache get   # fetch prebuilt Mathlib (optional but much faster)
lake build
```

The build is pinned: toolchain `leanprover/lean4:v4.36.0`, with the exact Mathlib
revision recorded in `lake-manifest.json`. Do not run `lake update` unless you intend
to move to a newer Mathlib — the proofs are checked against the pinned revision only.
CI builds the project on every push (`.github/workflows/lean_action_ci.yml`).

## What is machine-checked

Everything in `MOS/MultinomialOccurrence.lean` is proved. There is no `sorry` in the
file and no added axiom: `#print axioms` reports nothing beyond `[propext, Classical.choice,
Quot.sound]` — Lean's standard three — for every audited result, including the counting lemma
`card_paths_with_parts` (`|Occ⁻¹(o)| = binom(Σ o, o)`) and the `man_eq_sum_partitions`
derived from it.

Note that Mathlib has no theorem counting the orderings of a multiset. It defines
`Multiset.countPerms`, documented as "the number of permutations of a given multiset",
but that is *defined* as the multinomial formula and is nowhere connected to an actual
count. So the combinatorial content of the counting lemma is proved here from scratch,
by induction splitting an ordering on its head (`arrangements_eq_biUnion`) against the
division-free multinomial recursion `card m * multinomial(m.erase a) = count a m *
multinomial m`.

Reproduce that audit with:

```sh
lake env lean AxiomAudit.lean
```

It prints the axiom dependencies of 78 results. None carries `sorryAx`.
`axioms.log` is the committed output of that run. CI runs this same audit on every push
and fails the build if any result depends on `sorryAx` or on any axiom outside the three
above, so a green badge now means something.

Proved: the Manaian and its order-`p` and integer-argument forms; Lemma 1 in both the
`PATH(n)` and `PATH(n, p)` forms; Lemma 3 (the counting lemma) and Lemma 4 (the
occurrence-set form of the Manaian); Theorems 1–4; Theorem 5 in both its path form and
its occurrence-set form; the
closed form of the order-2 Manaian; Fibonacci; the Lucas sequences `U_n` and `V_n` as
Manaians; the closed forms of `U_n` and `V_n`, with the Lucas, Pell and Pell–Lucas
specializations; the characteristic-polynomial identities including the double root;
the Bernoulli identity `B_n = n! · Man(n, α)` with `α_i = −1/(i+1)!`; the partition
identity `p(n) = Man(n, α)` for the pentagonal `α`, with its occurrence-set form; the
addition formula for `Man(n + m, α)` and its order-2, Bernoulli and partition cases; the
`p`-bonacci numbers; the Narayana, Padovan and Perrin sequences; and the class-sum form of
Theorem 5, with the Bell numbers and the
explicit formulas for the Hermite and Legendre polynomials.

**Not every statement of the paper is formalized.** The reciprocal method and the
applications resting on it (overpartitions, secant, Euler, tangent, Fubini and Gregory
numbers) and the symmetric-function and Girard–Waring identities are checked numerically
only. The paper's formal verification section
gives the exact list. The theory is covered, including both finite-order (`length p`)
variants: `man_trunc_eq_sum_partitions` for the occurrence-set form over `OS(n, p)`, and
`man_add_trunc` for the addition formula.

Two things the formalization brought out that the paper's exposition hides.

Lemma 4 and Theorem 5's occurrence-set form are the *same* theorem about different
summands. Both are `sum_paths_eq_sum_partitions`, which groups a sum over `PATH(n)` by
occurrence vector whenever the summand depends only on a path's multiset — the paper's
permutation invariance. The paper proves them in two places by what read as two
arguments.

The finite-order addition formula has to be stated with `manZ`. Its index set
(`i + j ≤ p`) is not contained in the infinite-order one (`i ≤ n`, `j ≤ m`), nor the
reverse — they agree only where the summand is nonzero — and the extra terms vanish
*because* `Man` is `0` at negative arguments. Under `ℕ` subtraction `man _ (n - i)` would
be `man _ 0 = 1` for `i > n` and the formula would be false, so the paper's convention
`Man(x) = 0` for `x < 0` is load-bearing here in a way it never is for the
infinite-order form.

The closed form of `V_n` comes in two shapes, because the paper's coefficient
`n/(n−k) · binom(n−k,k)` divides. `lucasV_closed` uses the equivalent division-free
`2·binom(n−k,k) − binom(n−1−k,k)` and holds in any `CommRing`; `lucasV_closed_div` is
the paper's shape and needs a field of characteristic zero, since clearing the
denominator requires `(n − k)` to be nonzero *in the ring*. The division-free shape is
also what a formal statement needs: the paper's `binom(n−1−k,k−1)` is meant to vanish at
`k = 0`, but `ℕ` truncates `0 − 1` to `0`, making it `1` instead.

Some routes differ from the paper's. `bernoulli_eq_man` proves the Bernoulli identity
by induction on the recurrence rather than through the occurrence-set derivation of
the paper. The statement is the same; the derivation is not the one verified.
`pbonacci_eq_man` is likewise a direct induction; the Narayana and Padovan closed forms are
proved by Pascal's rule rather than read off the occurrence sets; `perrin_closed` is derived
from `perrin_eq_man` rather than from Girard–Waring; and the Bell and Hermite class sums are
evaluated by a first-step recurrence rather than by the paper's bijections.

The partition application rests on Mathlib's pentagonal number theorem
(`PowerSeries.pentagonalSeries`), but not on it alone: Mathlib's partition generating
function `Nat.Partition.genFun` leaves "when `f(i, c) = 1`, this is the generating function
for the partition function `p(n)`" as a TODO, so the missing link —
`partSeries_mul_pentagonalSeries`, that `∑ p(n) xⁿ` is the reciprocal of `∏ (1 - xᵐ)` — is
proved here, by multiplying Euler's two infinite products factor by factor. From it
`partCount_rec` extracts the pentagonal recurrence in the shape Theorem 2 wants, and
`partCount_eq_man` is the identity. The paper's sign is `prod_map_pentCoeff`:
`∏ α_k^{o_k} = (-1)^{∑ (j_k - 1) o_k}`, where `j_k` is the index of the generalized
pentagonal part `k` (`pentIdx`), tabulated for `k = 1, 2, 5, 7, 12, 15, 22, 26` in
`pentIdx_pentCoeff_table`. `card_partition_five` runs the paper's illustration through the
formal chain and gets `p(5) = 7`.

## Conventions

The Lean statements match the paper up to re-indexing, which the file documents in its
header. In short: a coefficient sequence is `α : ℕ → R` over a commutative ring, with
`α 0` unused; a finite sequence `(α₁, …, α_p)` is `trunc p α`; `manZ` extends the
Manaian to integer arguments with `Man(m) = 0` for `m < 0`; and `∑_{i=1}^{p} α_i
x_{n−i}` is written `∑ i ∈ range p, α (i + 1) * x (n - (i + 1))`.

The Lean development was drafted with the assistance of a large language model and
then checked by the Lean compiler. Compilation guarantees the proofs; it does not
guarantee that the statements say what the paper says, so that correspondence was
checked by hand.

## License

Apache License 2.0 — see `LICENSE`. This is the license Mathlib itself uses, so the
formalization and its dependency are under the same terms.

## Citing

Cite the paper for the mathematics. For the formalization, cite the archived
snapshot rather than the repository: the sorry-free status and the pinned Mathlib
revision are both properties of a particular commit, and `main` moves.

Version 1.2.1 is the snapshot the paper's claims were checked against:

> Manai, F. *Multinomial occurrence theorem for linear recursive sequences: paper
> and Lean 4 formalization*, version 1.2.1, Zenodo, 2026.
> [doi:10.5281/zenodo.24934091](https://doi.org/10.5281/zenodo.24934091)

To cite whichever release is newest instead, use the concept DOI
[10.5281/zenodo.24694109](https://doi.org/10.5281/zenodo.24694109) — it always
resolves to the latest version, and it is the one the paper cites. Version 1.2 is
[10.5281/zenodo.24930429](https://doi.org/10.5281/zenodo.24930429) and version 1.1 is
[10.5281/zenodo.24694110](https://doi.org/10.5281/zenodo.24694110). `CITATION.cff` carries the same details in
machine-readable form, which is what GitHub's "Cite this repository" button reads.

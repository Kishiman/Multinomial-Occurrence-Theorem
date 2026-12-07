/-
Copyright (c) 2026 Fares Manai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fares Manai
-/

/-
# Multinomial occurrence theorem for linear recursive sequences

Lean 4 / Mathlib formalization of the paper by Fares Manai.

Conventions used throughout (they match the paper up to re-indexing):

* A coefficient sequence is a function `α : ℕ → R` into a commutative ring; only `α 1, α 2, …`
  are used (`α 0` is ignored), exactly like the paper's "sequence starting from 1".
* `man α n` is the (infinite order) Manaian `Man(n, α)`.
* A *finite* sequence `(α₁, …, α_p)` is modelled by `trunc p α`, which is `α i` for `i ≤ p`
  and `0` beyond, so the order-`p` Manaian is `man (trunc p α)`.
* `manZ α m` extends the Manaian to integer arguments with `Man(m) = 0` for `m < 0`.
* Sums `∑_{i=1}^{p} α_i x_{n-i}` are written `∑ i ∈ range p, α (i + 1) * x (n - (i + 1))`.

Status: every statement below is proved. There is no `sorry` in this file and no added
axiom: `#print axioms` reports at most `[propext, Classical.choice, Quot.sound]` --
Lean's standard three -- for every one of the 78 results audited by `AxiomAudit.lean`,
the counting lemma `card_paths_with_parts` (the paper's `|Occ⁻¹(o)| = binom(Σ o, o)`)
and the `man_eq_sum_partitions` derived from it included.

Builds with `lake build` on toolchain `leanprover/lean4:v4.36.0` against the Mathlib
revision pinned in `lake-manifest.json`: 0 errors.

The paper's formal verification section lists what is and is not formalized here. The
finite-order (length `p`) variants of the theory are included: `man_trunc_eq_sum_partitions` for the occurrence-set form over `OS(n, p)` and
`man_add_trunc` for the `Man(n + m)` addition formula.

Two things the formalization brought out that the paper's exposition hides.

Lemma 4 and Theorem 5's occurrence-set form are the *same* theorem about different
summands: both are `sum_paths_eq_sum_partitions`, which groups a sum over `PATH(n)` by
occurrence vector whenever the summand depends only on a path's multiset. The paper
proves them in two places by what read as two arguments.

`man_add_trunc` must be stated with `manZ`, not `man`. Its index set (`1 ≤ i`, `1 ≤ j`,
`i + j ≤ p`) is not contained in `man_add`'s (`i ≤ n`, `j ≤ m`) nor the reverse; the two
agree only where the summand is nonzero, and the terms the paper's range admits beyond
`n` and `m` vanish *because* `Man` is `0` at negative arguments. Under `ℕ` subtraction
`man _ (n - i)` would be `man _ 0 = 1` for `i > n`, and the formula would be false. The
paper's convention `Man(x) = 0` for `x < 0` is therefore load-bearing for this statement
in a way it never is for the infinite-order one.

The closed form of `V_n(p, q)` is proved, in two shapes. `lucasV_closed` uses the
division-free coefficient `2 binom(n-k,k) - binom(n-1-k,k)` and holds in any `CommRing`;
`lucasV_closed_div` is the paper's `n/(n-k)` shape and needs `Field` + `CharZero`, since
clearing the denominator requires `(n - k : K) ≠ 0`. The division-free shape is also what
`ℕ` forces: `k - 1` truncates to `0` at `k = 0`, where the paper means the term to vanish.
The Lucas, Pell and Pell-Lucas specializations follow as `lucasV_one_closed`,
`lucasU_two_closed` and `lucasV_two_closed`.

Note also that `bernoulli_eq_man` proves the paper's Bernoulli identity by induction on
the recurrence, not along the paper's occurrence-set derivation; the statement is the
same, the route is not.

The partition application (section 10) uses Mathlib's pentagonal number theorem, but
Mathlib's partition generating function `Nat.Partition.genFun` stops short of the
unrestricted partition function (its own docstring leaves that a TODO), so
`partSeries_mul_pentagonalSeries` -- that `∑ p(n) xⁿ` is the reciprocal of `∏ (1 - xᵐ)` --
is proved here, by pairing Euler's two infinite products factor by factor.
-/
import Mathlib

open Finset

namespace Manaian

variable {R : Type*} [CommRing R]

/-! ## 1. The Manaian -/

/-- The Manaian `Man(n, α)`: `Man(0) = 1` and `Man(n) = ∑_{i=1}^{n} α_i Man(n - i)`. -/
def man (α : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), α ((i : ℕ) + 1) * man α (n - (i : ℕ))
decreasing_by all_goals first | omega | (simp_wf; omega)

@[simp] theorem man_zero (α : ℕ → R) : man α 0 = 1 := by
  first | rw [man] | simp [man]

/-- Defining equation of the (infinite order) Manaian, paper eq. (1). -/
theorem man_succ (α : ℕ → R) (n : ℕ) :
    man α (n + 1) = ∑ i ∈ range (n + 1), α (i + 1) * man α (n - i) := by
  first
    | (rw [man]; exact Fin.sum_univ_eq_sum_range (fun i => α (i + 1) * man α (n - i)) (n + 1))
    | (simp only [man]; exact Fin.sum_univ_eq_sum_range (fun i => α (i + 1) * man α (n - i)) (n + 1))

/-- A finite coefficient sequence `(α₁, …, α_p)`: equal to `α i` for `i ≤ p`, zero after. -/
def trunc (p : ℕ) (α : ℕ → R) (i : ℕ) : R := if i ≤ p then α i else 0

theorem trunc_of_le (α : ℕ → R) {p i : ℕ} (h : i ≤ p) : trunc p α i = α i := if_pos h

theorem trunc_of_lt (α : ℕ → R) {p i : ℕ} (h : p < i) : trunc p α i = 0 :=
  if_neg (show ¬ i ≤ p by omega)

/-- The Manaian on integer arguments: `Man(m) = 0` for `m < 0`. -/
def manZ (α : ℕ → R) (m : ℤ) : R := if m < 0 then 0 else man α m.toNat

theorem manZ_of_neg (α : ℕ → R) {m : ℤ} (h : m < 0) : manZ α m = 0 := if_pos h

theorem manZ_natCast (α : ℕ → R) (n : ℕ) : manZ α (n : ℤ) = man α n := by
  unfold manZ
  rw [if_neg (show ¬ ((n : ℤ) < 0) by omega)]
  simp

theorem manZ_zero (α : ℕ → R) : manZ α 0 = 1 := by
  simpa using manZ_natCast α 0

/-- Paper eq. (2): for a finite sequence of length `p`, and every integer `m ≠ 0`,
`Man(m) = ∑_{i=1}^{p} α_i Man(m - i)` (with `Man` of a negative number equal to `0`). -/
theorem manZ_rec (p : ℕ) (α : ℕ → R) (m : ℤ) (hm : m ≠ 0) :
    manZ (trunc p α) m = ∑ i ∈ range p, α (i + 1) * manZ (trunc p α) (m - (i + 1)) := by
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · rw [manZ_of_neg _ hneg]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [manZ_of_neg _ (show m - ((i : ℤ) + 1) < 0 by omega), mul_zero]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) + 1 := ⟨m.toNat - 1, by omega⟩
    have h1 : manZ (trunc p α) ((n : ℤ) + 1) = man (trunc p α) (n + 1) := by
      have := manZ_natCast (trunc p α) (n + 1)
      push_cast at this
      exact this
    rw [h1, man_succ]
    have e1 : ∑ i ∈ range (n + 1), trunc p α (i + 1) * man (trunc p α) (n - i)
        = ∑ i ∈ range (n + 1 + p), trunc p α (i + 1) * manZ (trunc p α) ((n : ℤ) - i) := by
      have e : ∑ i ∈ range (n + 1), trunc p α (i + 1) * man (trunc p α) (n - i)
          = ∑ i ∈ range (n + 1), trunc p α (i + 1) * manZ (trunc p α) ((n : ℤ) - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [show (n : ℤ) - i = ((n - i : ℕ) : ℤ) by omega, manZ_natCast]
      rw [e]
      apply Finset.sum_subset (Finset.range_mono (show n + 1 ≤ n + 1 + p by omega))
      intro i _ hi
      rw [mem_range] at hi
      rw [manZ_of_neg _ (show (n : ℤ) - i < 0 by omega), mul_zero]
    have e2 : ∑ i ∈ range p, α (i + 1) * manZ (trunc p α) ((n : ℤ) + 1 - (i + 1))
        = ∑ i ∈ range (n + 1 + p), trunc p α (i + 1) * manZ (trunc p α) ((n : ℤ) - i) := by
      have e : ∑ i ∈ range p, α (i + 1) * manZ (trunc p α) ((n : ℤ) + 1 - (i + 1))
          = ∑ i ∈ range p, trunc p α (i + 1) * manZ (trunc p α) ((n : ℤ) - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [trunc_of_le α (show i + 1 ≤ p by omega),
          show (n : ℤ) + 1 - (i + 1) = n - i by ring]
      rw [e]
      apply Finset.sum_subset (Finset.range_mono (show p ≤ n + 1 + p by omega))
      intro i _ hi
      rw [mem_range] at hi
      rw [trunc_of_lt α (show p < i + 1 by omega), zero_mul]
    rw [e1, e2]

/-- `Man(x) = [x = 0] + ∑_{i=1}^{p} α_i Man(x - i)` for every integer `x`. -/
theorem manZ_eq (p : ℕ) (α : ℕ → R) (x : ℤ) :
    manZ (trunc p α) x
      = (if x = 0 then 1 else 0) + ∑ i ∈ range p, α (i + 1) * manZ (trunc p α) (x - (i + 1)) := by
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl, manZ_zero, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [manZ_of_neg _ (show (0 : ℤ) - ((i : ℤ) + 1) < 0 by omega), mul_zero]
  · rw [if_neg hx, zero_add, manZ_rec p α x hx]

/-- Natural-number form of eq. (2), valid for `n ≥ p` and `n > 0`. -/
theorem man_trunc_rec (p : ℕ) (α : ℕ → R) (n : ℕ) (hn : p ≤ n) (hn0 : 0 < n) :
    man (trunc p α) n = ∑ i ∈ range p, α (i + 1) * man (trunc p α) (n - (i + 1)) := by
  rw [← manZ_natCast, manZ_rec p α (n : ℤ) (by omega)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show (n : ℤ) - ((i : ℤ) + 1) = ((n - (i + 1) : ℕ) : ℤ) by omega, manZ_natCast]

theorem man_trunc_one (p : ℕ) (hp : 1 ≤ p) (α : ℕ → R) : man (trunc p α) 1 = α 1 := by
  have h := man_succ (trunc p α) 0
  simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, man_zero,
    mul_one] at h
  rw [h, trunc_of_le α hp]

/-! ## 2. Paths (compositions) — Definition 2 and Lemma 1 -/

/-- `PATH(n)`: all sequences of positive integers whose sum is `n`. -/
def paths : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (range (n + 1)).biUnion fun i => (paths (n - i)).image (List.cons (i + 1))
decreasing_by all_goals first | omega | (simp_wf; omega)

/-- `paths n` is exactly the paper's `PATH(n)`. -/
theorem mem_paths : ∀ (n : ℕ) (l : List ℕ), l ∈ paths n ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l
    rcases n with _ | n
    · rw [paths, Finset.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => rfl
        | cons x t =>
          exfalso
          have hx : 0 < x := hpos x (by simp)
          simp only [List.sum_cons] at hsum
          omega
    · rw [paths]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, t, ht, rfl⟩
        rw [ih (n - i) (by omega)] at ht
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact ht.1 x hx
        · simp only [List.sum_cons]
          omega
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons x t =>
          have hx : 0 < x := hpos x (by simp)
          simp only [List.sum_cons] at hsum
          refine ⟨x - 1, by omega, t, ?_, ?_⟩
          · rw [ih (n - (x - 1)) (by omega)]
            exact ⟨fun y hy => hpos y (by simp [hy]), by omega⟩
          · congr 1
            omega

theorem paths_disjoint (n : ℕ) :
    ((range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => (paths (n - i)).image (List.cons (i + 1))) := by
  intro i _ j _ hij
  try simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l hl hl'
  rw [Finset.mem_image] at hl hl'
  obtain ⟨a, _, rfl⟩ := hl
  obtain ⟨b, _, h⟩ := hl'
  have := (List.cons_eq_cons.mp h).1
  exact hij (by omega)

/-- Lemma 1 (infinite order): `Man(n, α) = ∑_{k ∈ PATH(n)} ∏_{i ∈ k} α_i`. -/
theorem man_eq_sum_paths (α : ℕ → R) : ∀ n, man α n = ∑ l ∈ paths n, (l.map α).prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [paths]
      simp
    · rw [man_succ, paths, Finset.sum_biUnion (paths_disjoint n)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_image (fun a _ b _ h => List.cons_injective h), ih (n - i) (by omega),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp [List.map_cons, List.prod_cons]

/-- Lemma 1 (order `p`): only paths with all steps `≤ p` contribute (`PATH(n, p)`). -/
theorem man_trunc_eq_sum_paths (p : ℕ) (α : ℕ → R) (n : ℕ) :
    man (trunc p α) n = ∑ l ∈ (paths n).filter (fun l => ∀ x ∈ l, x ≤ p), (l.map α).prod := by
  rw [man_eq_sum_paths, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  split_ifs with h
  · congr 1
    apply List.map_congr_left
    intro x hx
    exact trunc_of_le α (h x hx)
  · push_neg at h
    obtain ⟨x, hx, hxp⟩ := h
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨x, hx, trunc_of_lt α hxp⟩

/-! ## 3. Occurrence sets and multinomials — Definitions 3–5, Lemmas 2–4

The occurrence set `OS(n)` is modelled by Mathlib's `Nat.Partition n` (a partition is
determined by how many times each part occurs, i.e. by its occurrence vector `o`). -/

/-- The multinomial `binom(Σ o, o)` of the occurrence vector of a partition. -/
def occMultinomial {n : ℕ} (π : n.Partition) : ℕ :=
  Nat.multinomial π.parts.toFinset (fun x => π.parts.count x)

/-! ### Lemma 3: the counting lemma

`|Occ⁻¹(o)| = binom(Σ o, o)`: the number of orderings of a multiset is the multinomial
coefficient of its multiplicities. Mathlib has the arithmetic (`Nat.multinomial_spec`) and
even a definition named `Multiset.countPerms`, but that is *defined* as the formula and is
nowhere connected to an actual count, so the combinatorial content is proved here.

The argument is induction on the multiset, splitting a nonempty ordering on its head: an
ordering of `m` is `a :: t` for some `a ∈ m` and some ordering `t` of `m.erase a`. The
matching arithmetic is `∑_{a ∈ m.toFinset} multinomial(m.erase a) = multinomial(m)`, which
we prove in the division-free form `card m * multinomial(m.erase a) = count a m *
multinomial m` and then sum, using `∑_a count a = card m`. -/

/-- `binom(Σ o, o)` for the multiplicity vector of a multiset; `occMultinomial π` is this
applied to `π.parts`. -/
def multiMultinomial (m : Multiset ℕ) : ℕ := Nat.multinomial m.toFinset (fun x => m.count x)

theorem occMultinomial_eq {n : ℕ} (π : n.Partition) :
    occMultinomial π = multiMultinomial π.parts := rfl

/-- The orderings of `m`: all lists whose underlying multiset is `m`. -/
noncomputable def arrangements (m : Multiset ℕ) : Finset (List ℕ) :=
  m.toList.permutations.toFinset

@[simp] theorem mem_arrangements {m : Multiset ℕ} {l : List ℕ} :
    l ∈ arrangements m ↔ (l : Multiset ℕ) = m := by
  rw [arrangements, List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe,
    Multiset.coe_toList]

/-- Splitting a nonempty ordering on its head. -/
theorem arrangements_eq_biUnion {m : Multiset ℕ} (hm : m ≠ 0) :
    arrangements m
      = m.toFinset.biUnion fun a => (arrangements (m.erase a)).image (List.cons a) := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_image, Multiset.mem_toFinset, mem_arrangements]
  constructor
  · intro hl
    rcases l with _ | ⟨a, t⟩
    · exact absurd hl.symm hm
    · refine ⟨a, ?_, t, ?_, rfl⟩
      · rw [← hl, ← Multiset.cons_coe]
        exact Multiset.mem_cons_self a _
      · rw [← hl, ← Multiset.cons_coe, Multiset.erase_cons_head]
  · rintro ⟨a, ha, t, ht, rfl⟩
    rw [← Multiset.cons_coe, ht, Multiset.cons_erase ha]

theorem card_arrangements_eq_sum {m : Multiset ℕ} (hm : m ≠ 0) :
    (arrangements m).card = ∑ a ∈ m.toFinset, (arrangements (m.erase a)).card := by
  rw [arrangements_eq_biUnion hm, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun a _ =>
      Finset.card_image_of_injective _ fun _ _ h => List.cons_injective h
  · intro a _ b _ hab
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro l ⟨t, _, rfl⟩ ⟨t', _, h⟩
    exact hab (List.head_eq_of_cons_eq h).symm

/-- One factorial peeled off the product of factorials of the multiplicities. -/
theorem prod_factorial_count_erase {m : Multiset ℕ} {a : ℕ} (ha : a ∈ m) :
    (∏ x ∈ m.toFinset, ((m.erase a).count x).factorial) * m.count a
      = ∏ x ∈ m.toFinset, (m.count x).factorial := by
  have hamem : a ∈ m.toFinset := Multiset.mem_toFinset.mpr ha
  obtain ⟨c, hc⟩ : ∃ c, m.count a = c + 1 :=
    ⟨m.count a - 1, by have := Multiset.count_pos.mpr ha; omega⟩
  have hcount : ∀ x ∈ m.toFinset.erase a,
      ((m.erase a).count x).factorial = (m.count x).factorial := fun x hx => by
    rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hx)]
  have h1 : ∏ x ∈ m.toFinset, ((m.erase a).count x).factorial
      = c.factorial * ∏ x ∈ m.toFinset.erase a, (m.count x).factorial := by
    rw [← Finset.mul_prod_erase m.toFinset
      (fun x => ((m.erase a).count x).factorial) hamem,
      Finset.prod_congr rfl hcount, Multiset.count_erase_self, hc, Nat.add_sub_cancel]
  have h2 : ∏ x ∈ m.toFinset, (m.count x).factorial
      = (c + 1).factorial * ∏ x ∈ m.toFinset.erase a, (m.count x).factorial := by
    rw [← Finset.mul_prod_erase m.toFinset (fun x => (m.count x).factorial) hamem, hc]
  rw [h1, h2, hc, Nat.factorial_succ]
  ring

theorem multiMultinomial_erase_eq (m : Multiset ℕ) (a : ℕ) :
    multiMultinomial (m.erase a)
      = Nat.multinomial m.toFinset (fun x => (m.erase a).count x) := by
  unfold multiMultinomial
  refine Nat.multinomial_congr_of_sdiff ?_ ?_ fun _ _ => rfl
  · exact Multiset.toFinset_subset.mpr (Multiset.erase_subset a m)
  · intro x hx
    rw [Finset.mem_sdiff, Multiset.mem_toFinset, Multiset.mem_toFinset] at hx
    exact Multiset.count_eq_zero.mpr hx.2

/-- The division-free form of the multinomial recursion. -/
theorem card_mul_multiMultinomial_erase {m : Multiset ℕ} {a : ℕ} (ha : a ∈ m) :
    Multiset.card m * multiMultinomial (m.erase a) = m.count a * multiMultinomial m := by
  obtain ⟨N, hN⟩ : ∃ N, Multiset.card m = N + 1 :=
    ⟨Multiset.card m - 1, by
      have : m ≠ 0 := fun h => by simp [h] at ha
      have := Multiset.card_pos.mpr this
      omega⟩
  have hPQ := prod_factorial_count_erase ha
  have specM : (∏ x ∈ m.toFinset, (m.count x).factorial) * multiMultinomial m
      = (N + 1).factorial := by
    unfold multiMultinomial
    rw [Nat.multinomial_spec, Multiset.toFinset_sum_count_eq, hN]
  have specE : (∏ x ∈ m.toFinset, ((m.erase a).count x).factorial)
      * multiMultinomial (m.erase a) = N.factorial := by
    rw [multiMultinomial_erase_eq, Nat.multinomial_spec]
    congr 1
    rw [Multiset.sum_count_eq_card fun b hb =>
      Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hb),
      Multiset.card_erase_of_mem ha, hN]
    rfl
  refine Nat.eq_of_mul_eq_mul_left
    (show 0 < ∏ x ∈ m.toFinset, ((m.erase a).count x).factorial from
      Finset.prod_pos fun x _ => Nat.factorial_pos _) ?_
  calc (∏ x ∈ m.toFinset, ((m.erase a).count x).factorial)
          * (Multiset.card m * multiMultinomial (m.erase a))
      = Multiset.card m
          * ((∏ x ∈ m.toFinset, ((m.erase a).count x).factorial)
              * multiMultinomial (m.erase a)) := by
        ring
    _ = (N + 1) * N.factorial := by rw [specE, hN]
    _ = (N + 1).factorial := (Nat.factorial_succ N).symm
    _ = (∏ x ∈ m.toFinset, (m.count x).factorial) * multiMultinomial m := specM.symm
    _ = ((∏ x ∈ m.toFinset, ((m.erase a).count x).factorial) * m.count a)
          * multiMultinomial m := by rw [hPQ]
    _ = (∏ x ∈ m.toFinset, ((m.erase a).count x).factorial)
          * (m.count a * multiMultinomial m) := by ring

theorem sum_multiMultinomial_erase {m : Multiset ℕ} (hm : m ≠ 0) :
    ∑ a ∈ m.toFinset, multiMultinomial (m.erase a) = multiMultinomial m := by
  refine Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hm) ?_
  calc Multiset.card m * ∑ a ∈ m.toFinset, multiMultinomial (m.erase a)
      = ∑ a ∈ m.toFinset, Multiset.card m * multiMultinomial (m.erase a) := Finset.mul_sum ..
    _ = ∑ a ∈ m.toFinset, m.count a * multiMultinomial m :=
        Finset.sum_congr rfl fun a ha =>
          card_mul_multiMultinomial_erase (Multiset.mem_toFinset.mp ha)
    _ = (∑ a ∈ m.toFinset, m.count a) * multiMultinomial m := (Finset.sum_mul ..).symm
    _ = Multiset.card m * multiMultinomial m := by rw [Multiset.toFinset_sum_count_eq]

/-- **The counting lemma**: a multiset has exactly `binom(Σ o, o)` orderings. -/
theorem card_arrangements (m : Multiset ℕ) : (arrangements m).card = multiMultinomial m := by
  induction m using Multiset.strongInductionOn with
  | _ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [arrangements, multiMultinomial]
    · rw [card_arrangements_eq_sum hm,
        Finset.sum_congr rfl fun a ha =>
          ih (m.erase a) (Multiset.erase_lt.mpr (Multiset.mem_toFinset.mp ha))]
      exact sum_multiMultinomial_erase hm

/-- Paper's Lemma 3: `|Occ⁻¹(o)| = binom(Σ o, o)`. -/
theorem card_paths_with_parts (n : ℕ) (π : n.Partition) :
    ((paths n).filter (fun l : List ℕ => (l : Multiset ℕ) = π.parts)).card = occMultinomial π := by
  have hset : (paths n).filter (fun l : List ℕ => (l : Multiset ℕ) = π.parts)
      = arrangements π.parts := by
    ext l
    simp only [Finset.mem_filter, mem_arrangements]
    refine ⟨fun h => h.2, fun h => ⟨(mem_paths n l).2 ⟨?_, ?_⟩, h⟩⟩
    · intro x hx
      exact π.parts_pos (by rw [← h]; exact Multiset.mem_coe.mpr hx)
    · rw [← Multiset.sum_coe, h]
      exact π.parts_sum
  rw [hset, card_arrangements, occMultinomial_eq]

/-- **Grouping a sum over `PATH(n)` by occurrence vector.** A summand that depends only
on the multiset of a path -- the paper's permutation invariance -- is constant on each
fibre of `Occ`, so the sum collapses to a multinomial-weighted sum over `OS(n)`, each
occurrence vector represented by `π.parts.toList`.

This is the one place the counting lemma is used; both Lemma 4 and the occurrence-set
form of Theorem 5 are instances of it. -/
theorem sum_paths_eq_sum_partitions (n : ℕ) (f : List ℕ → R)
    (hinv : ∀ l l' : List ℕ, (l : Multiset ℕ) = (l' : Multiset ℕ) → f l = f l') :
    ∑ l ∈ paths n, f l = ∑ π : n.Partition, (occMultinomial π : R) * f π.parts.toList := by
  have hcover : paths n = (Finset.univ : Finset n.Partition).biUnion
      (fun π => (paths n).filter (fun l : List ℕ => (l : Multiset ℕ) = π.parts)) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hl
      have h := (mem_paths n l).1 hl
      exact ⟨⟨(l : Multiset ℕ), fun {i} hi => h.1 i (Multiset.mem_coe.1 hi),
        by rw [Multiset.sum_coe]; exact h.2⟩, hl, rfl⟩
    · rintro ⟨π, hl, _⟩
      exact hl
  rw [hcover, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro π _
    have hconst : ∀ l ∈ (paths n).filter (fun l : List ℕ => (l : Multiset ℕ) = π.parts),
        f l = f π.parts.toList := by
      intro l hl
      rw [Finset.mem_filter] at hl
      exact hinv l _ (by rw [hl.2, Multiset.coe_toList])
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_paths_with_parts]
  · intro π₁ _ π₂ _ hne
    try simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (Nat.Partition.ext (h1.2.symm.trans h2.2))

/-- Paper's Lemma 4: `Man(n, α) = ∑_{o ∈ OS(n)} binom(Σ o, o) ∏ α_k^{o_k}`. -/
theorem man_eq_sum_partitions (α : ℕ → R) (n : ℕ) :
    man α n = ∑ π : n.Partition, (occMultinomial π : R) * (π.parts.map α).prod := by
  rw [man_eq_sum_paths,
    sum_paths_eq_sum_partitions n (fun l => (l.map α).prod) fun l l' h => by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, h, Multiset.map_coe, Multiset.prod_coe]]
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]

/-- Lemma 4 for a finite sequence of length `p`: only occurrence vectors supported on
`[1, p]` contribute, which is the paper's `OS(n, p)`. -/
theorem man_trunc_eq_sum_partitions (p : ℕ) (α : ℕ → R) (n : ℕ) :
    man (trunc p α) n
      = ∑ π ∈ (Finset.univ : Finset n.Partition).filter (fun π => ∀ i ∈ π.parts, i ≤ p),
          (occMultinomial π : R) * (π.parts.map α).prod := by
  rw [man_eq_sum_partitions, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs with h
  · congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun x hx => trunc_of_le α (h x hx))
  · push_neg at h
    obtain ⟨x, hx, hxp⟩ := h
    rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x, hx, trunc_of_lt α hxp⟩), mul_zero]

/-! ## 4. Theorems 1 and 3: sequences of finite order `p` -/

section FiniteOrder

variable (p : ℕ) (α u g : ℕ → R)

/-- Homogeneous part of the formula, with an indicator `p ≤ j + k` in place of the range
`j ∈ [p - k, p]` (see `hom_eq_paper`). -/
def hom (n : ℕ) : R :=
  ∑ k ∈ range p, ∑ j ∈ range (p + 1),
    if p ≤ j + k then manZ (trunc p α) ((n : ℤ) - j - k) * α j * u k else 0

/-- Non-homogeneous part `∑_{s=p}^{n} Man(n - s) g_s`. -/
def inhom (n : ℕ) : R := ∑ s ∈ Icc p n, manZ (trunc p α) ((n : ℤ) - s) * g s

theorem hom_of_lt {t : ℕ} (ht : t < p) : hom p α u t = 0 := by
  unfold hom
  apply Finset.sum_eq_zero
  intro k hk
  apply Finset.sum_eq_zero
  intro j hj
  rw [mem_range] at hk hj
  split_ifs with hjk
  · rw [manZ_of_neg _ (show (t : ℤ) - j - k < 0 by omega), zero_mul, zero_mul]
  · rfl

theorem inhom_of_lt {t : ℕ} (ht : t < p) : inhom p α g t = 0 := by
  unfold inhom
  rw [Finset.Icc_eq_empty (show ¬ p ≤ t by omega), Finset.sum_empty]

theorem hom_step {n : ℕ} (hn : p ≤ n) :
    hom p α u n = (∑ k ∈ range p, ∑ j ∈ range (p + 1),
        if p ≤ j + k then (if (n : ℤ) - j - k = 0 then α j * u k else 0) else 0)
      + ∑ i ∈ range p, α (i + 1) * hom p α u (n - (i + 1)) := by
  unfold hom
  have key : ∀ k ∈ range p, ∀ j ∈ range (p + 1),
      (if p ≤ j + k then manZ (trunc p α) ((n : ℤ) - j - k) * α j * u k else 0)
        = (if p ≤ j + k then (if (n : ℤ) - j - k = 0 then α j * u k else 0) else 0)
          + ∑ i ∈ range p, α (i + 1) *
              (if p ≤ j + k then
                manZ (trunc p α) (((n - (i + 1) : ℕ) : ℤ) - j - k) * α j * u k else 0) := by
    intro k _ j _
    by_cases hjk : p ≤ j + k
    · simp only [if_pos hjk]
      rw [manZ_eq p α ((n : ℤ) - j - k), add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · split_ifs <;> ring
      · apply Finset.sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [show (((n - (i + 1) : ℕ) : ℤ) - j - k) = (n : ℤ) - j - k - ((i : ℤ) + 1) by omega]
        ring
    · simp only [if_neg hjk, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun j hj => key k hk j hj))]
  simp only [Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_comm

theorem inhom_step {n : ℕ} (hn : p ≤ n) :
    inhom p α g n = g n + ∑ i ∈ range p, α (i + 1) * inhom p α g (n - (i + 1)) := by
  unfold inhom
  have key : ∀ s ∈ Icc p n, manZ (trunc p α) ((n : ℤ) - s) * g s
      = (if (n : ℤ) - s = 0 then g s else 0)
        + ∑ i ∈ range p, α (i + 1) * (manZ (trunc p α) (((n - (i + 1) : ℕ) : ℤ) - s) * g s) := by
    intro s _
    rw [manZ_eq p α ((n : ℤ) - s), add_mul, Finset.sum_mul]
    congr 1
    · split_ifs <;> ring
    · apply Finset.sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [show (((n - (i + 1) : ℕ) : ℤ) - s) = (n : ℤ) - s - ((i : ℤ) + 1) by omega]
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single n]
    · rw [if_pos (sub_self _)]
    · intro s _ hs
      rw [if_neg (show (n : ℤ) - s ≠ 0 by omega)]
    · intro h
      exfalso
      exact h (mem_Icc.2 ⟨hn, le_rfl⟩)
  · simp only [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (show n - (i + 1) ≤ n by omega))
    intro s hs hs'
    rw [mem_Icc] at hs hs'
    rw [manZ_of_neg _ (show ((n - (i + 1) : ℕ) : ℤ) - s < 0 by omega), zero_mul, mul_zero]

theorem forcing_eq {n : ℕ} (hn : p ≤ n) :
    (∑ k ∈ range p, ∑ j ∈ range (p + 1),
        if p ≤ j + k then (if (n : ℤ) - j - k = 0 then α j * u k else 0) else 0)
      = ∑ k ∈ range p, if n ≤ p + k then α (n - k) * u k else 0 := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  by_cases h : n ≤ p + k
  · rw [if_pos h, Finset.sum_eq_single (n - k)]
    · split_ifs <;> first | rfl | (exfalso; omega)
    · intro j _ hj
      split_ifs <;> first | rfl | (exfalso; omega)
    · intro hnot
      rw [mem_range] at hnot
      exfalso
      omega
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    split_ifs <;> first | rfl | (exfalso; omega)

theorem forcing_reflect {n : ℕ} (hn : p ≤ n) :
    (∑ k ∈ range p, if n ≤ p + k then α (n - k) * u k else 0)
      = ∑ i ∈ range p, if n - (i + 1) < p then α (i + 1) * u (n - (i + 1)) else 0 := by
  have hL : (∑ k ∈ range p, if n ≤ p + k then α (n - k) * u k else 0)
      = ∑ k ∈ range n, if n ≤ p + k ∧ k < p then α (n - k) * u k else 0 := by
    rw [← Finset.sum_subset (Finset.range_mono hn)]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      split_ifs <;> first | rfl | (exfalso; omega)
    · intro k _ hk
      rw [mem_range] at hk
      rw [if_neg (show ¬(n ≤ p + k ∧ k < p) by omega)]
  have hR : (∑ i ∈ range p, if n - (i + 1) < p then α (i + 1) * u (n - (i + 1)) else 0)
      = ∑ i ∈ range n, if i < p ∧ n - (i + 1) < p then α (i + 1) * u (n - (i + 1)) else 0 := by
    rw [← Finset.sum_subset (Finset.range_mono hn)]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      split_ifs <;> first | rfl | (exfalso; omega)
    · intro i _ hi
      rw [mem_range] at hi
      rw [if_neg (show ¬(i < p ∧ n - (i + 1) < p) by omega)]
  rw [hL, hR]
  conv_lhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [show n - (n - 1 - j) = j + 1 by omega, show n - 1 - j = n - (j + 1) by omega]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Core of Theorems 1 and 3 (all `n ≥ p` at once, by strong induction). -/
theorem main_formula (hu : ∀ n, p ≤ n → u n = g n + ∑ i ∈ range p, α (i + 1) * u (n - (i + 1))) :
    ∀ n, p ≤ n → u n = hom p α u n + inhom p α g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h1 : ∀ i ∈ range p, α (i + 1) * u (n - (i + 1))
        = (α (i + 1) * hom p α u (n - (i + 1)) + α (i + 1) * inhom p α g (n - (i + 1)))
          + (if n - (i + 1) < p then α (i + 1) * u (n - (i + 1)) else 0) := by
      intro i hi
      rw [mem_range] at hi
      by_cases h : n - (i + 1) < p
      · rw [if_pos h, hom_of_lt p α u h, inhom_of_lt p α g h]
        ring
      · rw [if_neg h, ih (n - (i + 1)) (by omega) (by omega)]
        ring
    rw [hu n hn, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hom_step p α u hn, inhom_step p α g hn, forcing_eq p α u hn, forcing_reflect p α u hn]
    ring

theorem hom_eq_paper (n : ℕ) :
    hom p α u n
      = ∑ k ∈ range p, ∑ j ∈ Icc (p - k) p, manZ (trunc p α) ((n : ℤ) - j - k) * α j * u k := by
  unfold hom
  apply Finset.sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor <;> intro h <;> omega

theorem inhom_eq_paper (n : ℕ) :
    inhom p α g n = ∑ s ∈ Icc p n, man (trunc p α) (n - s) * g s := by
  unfold inhom
  apply Finset.sum_congr rfl
  intro s hs
  rw [mem_Icc] at hs
  rw [show (n : ℤ) - s = ((n - s : ℕ) : ℤ) by omega, manZ_natCast]

end FiniteOrder

/-- **Theorem 3** (non-homogeneous, order `p`). If `u n = g n + ∑_{i=1}^{p} α_i u(n - i)` for
`n ≥ p`, then for all `n ≥ p`
`u n = ∑_{k=0}^{p-1} ∑_{j=p-k}^{p} Man(n-j-k) α_j u_k + ∑_{s=p}^{n} Man(n - s) g_s`.
(The last sum is the paper's `∑_{m=0}^{n-p} Man(m) g_{n-m}` with `s = n - m`.) -/
theorem thm_nonhomogeneous_order_p (p : ℕ) (α u g : ℕ → R)
    (hu : ∀ n, p ≤ n → u n = g n + ∑ i ∈ range p, α (i + 1) * u (n - (i + 1)))
    (n : ℕ) (hn : p ≤ n) :
    u n = (∑ k ∈ range p, ∑ j ∈ Icc (p - k) p, manZ (trunc p α) ((n : ℤ) - j - k) * α j * u k)
      + ∑ s ∈ Icc p n, man (trunc p α) (n - s) * g s := by
  rw [← hom_eq_paper p α u n, ← inhom_eq_paper p α g n]
  exact main_formula p α u g hu n hn

/-- **Theorem 1** (homogeneous, order `p`). -/
theorem thm_homogeneous_order_p (p : ℕ) (α u : ℕ → R)
    (hu : ∀ n, p ≤ n → u n = ∑ i ∈ range p, α (i + 1) * u (n - (i + 1)))
    (n : ℕ) (hn : p ≤ n) :
    u n = ∑ k ∈ range p, ∑ j ∈ Icc (p - k) p, manZ (trunc p α) ((n : ℤ) - j - k) * α j * u k := by
  have h := thm_nonhomogeneous_order_p p α u 0
    (fun m hm => by rw [hu m hm, Pi.zero_apply, zero_add]) n hn
  simpa using h

/-! ## 5. Theorems 2 and 4: infinite order -/

/-- **Theorem 2**: if `u (n+1) = ∑_{i=1}^{n+1} α_i u(n+1-i)` then `u n = u 0 · Man(n, α)`. -/
theorem thm_homogeneous_infinite (α u : ℕ → R)
    (hu : ∀ n, u (n + 1) = ∑ i ∈ range (n + 1), α (i + 1) * u (n - i)) (n : ℕ) :
    u n = u 0 * man α n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp
    · rw [hu, man_succ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [ih (n - i) (by omega)]
      ring

/-- Triangle re-indexing of a double sum. -/
theorem tri (F : ℕ → ℕ → R) (n : ℕ) :
    ∑ s ∈ range (n + 1), ∑ i ∈ range (n - s + 1), F s i
      = ∑ i ∈ range (n + 1), ∑ s ∈ range (n - i + 1), F s i := by
  have h1 : ∀ s ∈ range (n + 1), ∑ i ∈ range (n - s + 1), F s i
      = ∑ i ∈ range (n + 1), if s + i ≤ n then F s i else 0 := by
    intro s hs
    rw [mem_range] at hs
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor <;> intro h <;> omega
  have h2 : ∀ i ∈ range (n + 1), ∑ s ∈ range (n - i + 1), F s i
      = ∑ s ∈ range (n + 1), if s + i ≤ n then F s i else 0 := by
    intro i hi
    rw [mem_range] at hi
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor <;> intro h <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Convolution form: if `v 0 = h 0` and `v (n+1) = h (n+1) + ∑ α_i v(n+1-i)`,
then `v n = ∑_{s=0}^{n} Man(n - s) h s`. -/
theorem man_conv (α v h : ℕ → R) (h0 : v 0 = h 0)
    (hv : ∀ n, v (n + 1) = h (n + 1) + ∑ i ∈ range (n + 1), α (i + 1) * v (n - i)) (n : ℕ) :
    v n = ∑ s ∈ range (n + 1), man α (n - s) * h s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [h0]
    · rw [hv]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [Nat.sub_self, man_zero, one_mul, add_comm (h (n + 1))]
      congr 1
      have e1 : ∀ i ∈ range (n + 1), α (i + 1) * v (n - i)
          = ∑ s ∈ range (n - i + 1), α (i + 1) * (man α (n - i - s) * h s) := by
        intro i hi
        rw [mem_range] at hi
        rw [ih (n - i) (by omega), Finset.mul_sum]
      have e2 : ∀ s ∈ range (n + 1), man α (n + 1 - s) * h s
          = ∑ i ∈ range (n - s + 1), α (i + 1) * (man α (n - i - s) * h s) := by
        intro s hs
        rw [mem_range] at hs
        rw [show n + 1 - s = (n - s) + 1 by omega, man_succ, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [show n - s - i = n - i - s by omega]
        ring
      rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
      exact (tri (fun s i => α (i + 1) * (man α (n - i - s) * h s)) n).symm

/-- Forcing term `h₀ = c`, `h_s = g_s` for `s ≥ 1`. -/
def initForce (c : R) (g : ℕ → R) (s : ℕ) : R := if s = 0 then c else g s

/-- **Theorem 4**: if `u (n+1) = g (n+1) + ∑_{i=1}^{n+1} α_i u(n+1-i)` then
`u n = u 0 · Man(n) + ∑_{s=1}^{n} Man(n - s) g_s`
(the paper's `∑_{m=0}^{n-1} g_{n-m} Man(m)`). -/
theorem thm_nonhomogeneous_infinite (α u g : ℕ → R)
    (hu : ∀ n, u (n + 1) = g (n + 1) + ∑ i ∈ range (n + 1), α (i + 1) * u (n - i)) (n : ℕ) :
    u n = u 0 * man α n + ∑ i ∈ range n, man α (n - (i + 1)) * g (i + 1) := by
  have key := man_conv α u (initForce (u 0) g) (by rw [initForce, if_pos rfl])
    (fun k => by rw [initForce, if_neg (Nat.add_one_ne_zero k)]; exact hu k) n
  have e : ∀ i ∈ range n, man α (n - (i + 1)) * initForce (u 0) g (i + 1)
      = man α (n - (i + 1)) * g (i + 1) := by
    intro i _
    rw [initForce, if_neg (Nat.add_one_ne_zero i)]
  rw [key, Finset.sum_range_succ', Finset.sum_congr rfl e, Nat.sub_zero, initForce, if_pos rfl]
  ring

/-! ## 6. Theorem 5: variable coefficients -/

/-- `F^{PATH}(k) = ∏_i F(n - k_1 - … - k_{i-1}, k_i)`. -/
def fpath (F : ℕ → ℕ → R) : ℕ → List ℕ → R
  | _, [] => 1
  | n, k :: t => F n k * fpath F (n - k) t

/-- **Theorem 5** (path form): if `u n = ∑_{k=1}^{n} F(n,k) u(n-k)` for `n ≥ 1`, then
`u n = u 0 · ∑_{k ∈ PATH(n)} F^{PATH}(k)`. -/
theorem thm_variable_coefficients (F : ℕ → ℕ → R) (u : ℕ → R)
    (hu : ∀ n, u (n + 1) = ∑ k ∈ range (n + 1), F (n + 1) (k + 1) * u (n - k)) :
    ∀ n, u n = u 0 * ∑ l ∈ paths n, fpath F n l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [paths]
      simp [fpath]
    · rw [hu, paths, Finset.sum_biUnion (paths_disjoint n), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [Finset.sum_image (fun a _ b _ h => List.cons_injective h), ih (n - i) (by omega)]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [fpath, show n + 1 - (i + 1) = n - i by omega]
      ring

/-! ### Theorem 5, occurrence-set form

The paper states this as: *if* `F^{PATH}` is permutation invariant, *then there exists* a
function `F^{OS}` on `OS(n)` with `F^{OS}(Occ(k)) = F^{PATH}(k)`, and the sum over
`PATH(n)` may be replaced by a multinomial-weighted sum over `OS(n)`.

The existential has no content once invariance is assumed -- it is witnessed by evaluating
`F^{PATH}` at any representative of the occurrence vector -- so `fos` below *is* that
witness and `fpath_eq_fos` is the paper's defining property. The mathematical content is
the summation formula, which is `sum_paths_eq_sum_partitions` applied to `fpath`: the same
grouping that gives Lemma 4, so the counting lemma is what does the work here too. -/

/-- The paper's `F^{OS}`, realised by evaluating `F^{PATH}` at a representative path. -/
noncomputable def fos (F : ℕ → ℕ → R) {n : ℕ} (π : n.Partition) : R :=
  fpath F n π.parts.toList

/-- The paper's defining property of `F^{OS}`: `F^{OS}(Occ(k)) = F^{PATH}(k)` for every
`k ∈ PATH(n)`, given permutation invariance of `F^{PATH}`. -/
theorem fpath_eq_fos (F : ℕ → ℕ → R) (n : ℕ)
    (hinv : ∀ l l' : List ℕ, l.Perm l' → fpath F n l = fpath F n l')
    (π : n.Partition) (l : List ℕ) (hl : (l : Multiset ℕ) = π.parts) :
    fpath F n l = fos F π :=
  hinv l _ (Multiset.coe_eq_coe.mp (by rw [hl, Multiset.coe_toList]))

/-- **Theorem 5, occurrence-set form.** If `F^{PATH}` is permutation invariant then
`u n = u 0 ∑_{o ∈ OS(n)} binom(Σ o, o) F^{OS}(o)`. -/
theorem thm_variable_coefficients_os (F : ℕ → ℕ → R) (u : ℕ → R)
    (hu : ∀ n, u (n + 1) = ∑ k ∈ range (n + 1), F (n + 1) (k + 1) * u (n - k)) (n : ℕ)
    (hinv : ∀ l l' : List ℕ, l.Perm l' → fpath F n l = fpath F n l') :
    u n = u 0 * ∑ π : n.Partition, (occMultinomial π : R) * fos F π := by
  rw [thm_variable_coefficients F u hu n,
    sum_paths_eq_sum_partitions n (fpath F n) fun l l' h =>
      hinv l l' (Multiset.coe_eq_coe.mp h)]
  rfl

/-! ## 7. Second order sequences -/

/-- The finite sequence `(x, y)`. -/
def c2 (x y : R) : ℕ → R
  | 1 => x
  | 2 => y
  | _ => 0

@[simp] theorem c2_one (x y : R) : c2 x y 1 = x := rfl
@[simp] theorem c2_two (x y : R) : c2 x y 2 = y := rfl

theorem man_two_rec (α : ℕ → R) (n : ℕ) :
    man (trunc 2 α) (n + 2) = α 1 * man (trunc 2 α) (n + 1) + α 2 * man (trunc 2 α) n := by
  rw [man_trunc_rec 2 α (n + 2) (by omega) (by omega), Finset.sum_range_succ,
    Finset.sum_range_one]
  have e1 : n + 2 - (0 + 1) = n + 1 := by omega
  have e2 : n + 2 - (1 + 1) = n := by omega
  rw [e1, e2]
  try norm_num

/-- Second order case of Theorem 1: `u (n+2) = Man(n) α₂ u₀ + Man(n+1) u₁`. -/
theorem second_order (α u : ℕ → R) (hu : ∀ n, u (n + 2) = α 1 * u (n + 1) + α 2 * u n) :
    ∀ n, u (n + 2) = man (trunc 2 α) n * α 2 * u 0 + man (trunc 2 α) (n + 1) * u 1
  | 0 => by
    have h0 : u 2 = α 1 * u 1 + α 2 * u 0 := hu 0
    show u 2 = man (trunc 2 α) 0 * α 2 * u 0 + man (trunc 2 α) 1 * u 1
    rw [h0, man_zero, man_trunc_one 2 (by norm_num) α]
    ring
  | 1 => by
    have h0 : u 2 = α 1 * u 1 + α 2 * u 0 := hu 0
    have h1 : u 3 = α 1 * u 2 + α 2 * u 1 := hu 1
    have m2 : man (trunc 2 α) 2 = α 1 * man (trunc 2 α) 1 + α 2 * man (trunc 2 α) 0 :=
      man_two_rec α 0
    show u 3 = man (trunc 2 α) 1 * α 2 * u 0 + man (trunc 2 α) 2 * u 1
    rw [h1, h0, m2, man_zero, man_trunc_one 2 (by norm_num) α]
    ring
  | n + 2 => by
    have h : u (n + 4) = α 1 * u (n + 3) + α 2 * u (n + 2) := hu (n + 2)
    have i1 : u (n + 3) = man (trunc 2 α) (n + 1) * α 2 * u 0 + man (trunc 2 α) (n + 2) * u 1 :=
      second_order α u hu (n + 1)
    have i0 : u (n + 2) = man (trunc 2 α) n * α 2 * u 0 + man (trunc 2 α) (n + 1) * u 1 :=
      second_order α u hu n
    have m2 : man (trunc 2 α) (n + 3) = α 1 * man (trunc 2 α) (n + 2) + α 2 * man (trunc 2 α) (n + 1) :=
      man_two_rec α (n + 1)
    have m1 : man (trunc 2 α) (n + 2) = α 1 * man (trunc 2 α) (n + 1) + α 2 * man (trunc 2 α) n :=
      man_two_rec α n
    show u (n + 4) = man (trunc 2 α) (n + 2) * α 2 * u 0 + man (trunc 2 α) (n + 3) * u 1
    rw [h, i1, i0, m2, m1]
    ring

/-- One term `binom(n-k, k) a^{n-2k} b^k`. -/
def bterm (a b : R) (n k : ℕ) : R := ((n - k).choose k : R) * a ^ (n - 2 * k) * b ^ k

/-- `∑_{k=0}^{⌊n/2⌋} binom(n-k, k) a^{n-2k} b^k` (terms with `2k > n` vanish). -/
def bin2 (a b : R) (n : ℕ) : R := ∑ k ∈ range (n + 1), bterm a b n k

theorem bterm_step (a b : R) (n k : ℕ) (hk : k ≤ n) :
    bterm a b (n + 2) (k + 1) = a * bterm a b (n + 1) (k + 1) + b * bterm a b n k := by
  unfold bterm
  rcases Nat.lt_or_ge (2 * k) n with h | h
  · rw [show n + 2 - (k + 1) = (n - k) + 1 by omega, Nat.choose_succ_succ,
      show n + 1 - (k + 1) = n - k by omega,
      show n + 2 - 2 * (k + 1) = n - 2 * k by omega,
      show n - 2 * k = (n + 1 - 2 * (k + 1)) + 1 by omega]
    push_cast
    ring
  · rcases Nat.lt_or_ge n (2 * k) with h' | h'
    · rw [Nat.choose_eq_zero_of_lt (show n + 2 - (k + 1) < k + 1 by omega),
        Nat.choose_eq_zero_of_lt (show n + 1 - (k + 1) < k + 1 by omega),
        Nat.choose_eq_zero_of_lt (show n - k < k by omega)]
      simp
    · have hn : n = 2 * k := by omega
      subst hn
      rw [show 2 * k + 2 - (k + 1) = k + 1 by omega, show 2 * k + 1 - (k + 1) = k by omega,
        show 2 * k - k = k by omega, show 2 * k + 2 - 2 * (k + 1) = 0 by omega,
        show 2 * k - 2 * k = 0 by omega, Nat.choose_self, Nat.choose_self,
        Nat.choose_eq_zero_of_lt (show k < k + 1 by omega)]
      push_cast
      ring

theorem bin2_rec (a b : R) (n : ℕ) : bin2 a b (n + 2) = a * bin2 a b (n + 1) + b * bin2 a b n := by
  have s1 : ∑ k ∈ range (n + 2 + 1), bterm a b (n + 2) k
      = (∑ k ∈ range (n + 1), bterm a b (n + 2) (k + 1) + bterm a b (n + 2) (n + 1 + 1))
        + bterm a b (n + 2) 0 := by
    rw [Finset.sum_range_succ' (bterm a b (n + 2)) (n + 2)]
    congr 1
    exact Finset.sum_range_succ (fun k => bterm a b (n + 2) (k + 1)) (n + 1)
  have s2 : ∑ k ∈ range (n + 1 + 1), bterm a b (n + 1) k
      = ∑ k ∈ range (n + 1), bterm a b (n + 1) (k + 1) + bterm a b (n + 1) 0 :=
    Finset.sum_range_succ' (bterm a b (n + 1)) (n + 1)
  have hstep : ∑ k ∈ range (n + 1), bterm a b (n + 2) (k + 1)
      = a * ∑ k ∈ range (n + 1), bterm a b (n + 1) (k + 1)
        + b * ∑ k ∈ range (n + 1), bterm a b n k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact bterm_step a b n k (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have h0 : bterm a b (n + 2) (n + 1 + 1) = 0 := by
    unfold bterm
    rw [Nat.choose_eq_zero_of_lt (show n + 2 - (n + 1 + 1) < n + 1 + 1 by omega)]
    simp
  have h1 : bterm a b (n + 2) 0 = a * bterm a b (n + 1) 0 := by
    unfold bterm
    simp only [Nat.sub_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      mul_one]
    ring
  unfold bin2
  rw [s1, s2, hstep, h0, h1]
  ring

/-- Closed form of the Manaian of order 2:
`Man(n, (α₁, α₂)) = ∑_{k=0}^{⌊n/2⌋} binom(n-k, k) α₁^{n-2k} α₂^k`. -/
theorem man_two_closed (α : ℕ → R) : ∀ n, man (trunc 2 α) n = bin2 (α 1) (α 2) n
  | 0 => by simp [bin2, bterm]
  | 1 => by
    rw [man_trunc_one 2 (by norm_num)]
    simp [bin2, bterm, Finset.sum_range_succ]
  | n + 2 => by
    rw [man_two_rec, bin2_rec, man_two_closed α n, man_two_closed α (n + 1)]

/-! ### Fibonacci -/

theorem fib_eq_man : ∀ n : ℕ, (Nat.fib (n + 1) : R) = man (trunc 2 (fun _ => (1 : R))) n
  | 0 => by simp
  | 1 => by
    show (Nat.fib 2 : R) = man (trunc 2 (fun _ => (1 : R))) 1
    rw [man_trunc_one 2 (by norm_num)]
    simp [Nat.fib_two]
  | n + 2 => by
    have h : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have i0 : (Nat.fib (n + 1) : R) = man (trunc 2 (fun _ => (1 : R))) n := fib_eq_man n
    have i1 : (Nat.fib (n + 2) : R) = man (trunc 2 (fun _ => (1 : R))) (n + 1) :=
      fib_eq_man (n + 1)
    have m : man (trunc 2 (fun _ => (1 : R))) (n + 2)
        = 1 * man (trunc 2 (fun _ => (1 : R))) (n + 1) + 1 * man (trunc 2 (fun _ => (1 : R))) n :=
      man_two_rec _ n
    show (Nat.fib (n + 3) : R) = man (trunc 2 (fun _ => (1 : R))) (n + 2)
    rw [h, Nat.cast_add, i0, i1, m]
    ring

/-- Lucas' formula `F_{n+1} = ∑_k binom(n-k, k)`. -/
theorem fib_eq_sum_choose (n : ℕ) :
    (Nat.fib (n + 1) : R) = ∑ k ∈ range (n + 1), ((n - k).choose k : R) := by
  rw [fib_eq_man, man_two_closed]
  simp [bin2, bterm]

/-! ### Lucas sequences -/

def lucasU (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

def lucasV (P Q : R) : ℕ → R
  | 0 => 2
  | 1 => P
  | n + 2 => P * lucasV P Q (n + 1) - Q * lucasV P Q n

theorem lucasU_rec (P Q : R) (n : ℕ) :
    lucasU P Q (n + 2) = c2 P (-Q) 1 * lucasU P Q (n + 1) + c2 P (-Q) 2 * lucasU P Q n := by
  rw [c2_one, c2_two, lucasU]
  ring

theorem lucasV_rec (P Q : R) (n : ℕ) :
    lucasV P Q (n + 2) = c2 P (-Q) 1 * lucasV P Q (n + 1) + c2 P (-Q) 2 * lucasV P Q n := by
  rw [c2_one, c2_two, lucasV]
  ring

/-- `U_{n+1}(P, Q) = Man(n, (P, -Q))`. -/
theorem lucasU_eq_man (P Q : R) (n : ℕ) :
    lucasU P Q (n + 1) = man (trunc 2 (c2 P (-Q))) n := by
  rcases n with _ | n
  · show lucasU P Q 1 = man (trunc 2 (c2 P (-Q))) 0
    rw [man_zero, lucasU]
  · show lucasU P Q (n + 2) = man (trunc 2 (c2 P (-Q))) (n + 1)
    rw [second_order (c2 P (-Q)) (lucasU P Q) (lucasU_rec P Q) n]
    simp [lucasU]

/-- `U_{n+1}(P, Q) = ∑_k binom(n-k, k) P^{n-2k} (-Q)^k`. -/
theorem lucasU_closed (P Q : R) (n : ℕ) :
    lucasU P Q (n + 1) = ∑ k ∈ range (n + 1), ((n - k).choose k : R) * P ^ (n - 2 * k) * (-Q) ^ k := by
  rw [lucasU_eq_man, man_two_closed, c2_one, c2_two]
  rfl

/-- `V_{n+2}(P, Q) = Man(n+2, (P, -Q)) - Q · Man(n, (P, -Q))`. -/
theorem lucasV_eq_man (P Q : R) (n : ℕ) :
    lucasV P Q (n + 2) = man (trunc 2 (c2 P (-Q))) (n + 2) - Q * man (trunc 2 (c2 P (-Q))) n := by
  rw [second_order (c2 P (-Q)) (lucasV P Q) (lucasV_rec P Q) n, man_two_rec, c2_one, c2_two]
  simp only [lucasV]
  ring

/-! ### Closed form of the Lucas sequence of the second kind

The paper states the closed form of `V_n` as
`V_n = n ∑_{k=0}^{⌊n/2⌋} ((-1)^k / (n-k)) binom(n-k,k) P^{n-2k} Q^k`, which divides and so
cannot live in a `CommRing`. The division-free coefficient is the one the paper derives one
line earlier, `binom(n-k,k) + binom(n-1-k,k-1)`; we use Pascal's rule to write it as
`2 binom(n-k,k) - binom(n-1-k,k)`, which avoids `k - 1` -- in `ℕ` that truncates at `k = 0`
to `0 - 1 = 0`, giving `binom(n-1,0) = 1` where the paper means `0`.

`lucasV_closed` is the `CommRing` statement; `lucasV_closed_div` is the paper's form, over a
field of characteristic zero. Both need `n ≥ 1`, as the paper says: at `n = 0` the right-hand
side is `1` while `V_0 = 2`. -/

/-- One term of the closed form of `V_n`: `(2 binom(n-k,k) - binom(n-1-k,k)) a^{n-2k} b^k`. -/
def vterm (a b : R) (n k : ℕ) : R :=
  (2 * ((n - k).choose k : R) - ((n - 1 - k).choose k : R)) * a ^ (n - 2 * k) * b ^ k

/-- `∑_{k=0}^{⌊n/2⌋} (2 binom(n-k,k) - binom(n-1-k,k)) a^{n-2k} b^k`
(terms with `2k > n` vanish, since both binomials do). -/
def vin2 (a b : R) (n : ℕ) : R := ∑ k ∈ range (n + 1), vterm a b n k

theorem vterm_zero (a b : R) (n : ℕ) : vterm a b n 0 = bterm a b n 0 := by
  unfold vterm bterm
  simp
  ring

/-- The term-by-term content of `vin2_eq`: Pascal's rule. -/
theorem vterm_succ (a b : R) (n k : ℕ) (hk : k ≤ n) :
    vterm a b (n + 2) (k + 1) = bterm a b (n + 2) (k + 1) + b * bterm a b n k := by
  unfold vterm bterm
  rw [show n + 2 - (k + 1) = (n - k) + 1 by omega,
    show n + 2 - 1 - (k + 1) = n - k by omega,
    show n + 2 - 2 * (k + 1) = n - 2 * k by omega,
    Nat.choose_succ_succ' (n - k) k]
  push_cast
  ring

/-- `V` is `Man(n) - Q·Man(n-2)` and this is the sum side of that: the two `bin2` sums merge
into a single `vin2` sum. -/
theorem vin2_eq (a b : R) (n : ℕ) : vin2 a b (n + 2) = bin2 a b (n + 2) + b * bin2 a b n := by
  have hvtop : vterm a b (n + 2) (n + 1 + 1) = 0 := by
    unfold vterm
    rw [Nat.choose_eq_zero_of_lt (show n + 2 - (n + 1 + 1) < n + 1 + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n + 2 - 1 - (n + 1 + 1) < n + 1 + 1 by omega)]
    simp
  have hbtop : bterm a b (n + 2) (n + 1 + 1) = 0 := by
    unfold bterm
    rw [Nat.choose_eq_zero_of_lt (show n + 2 - (n + 1 + 1) < n + 1 + 1 by omega)]
    simp
  have hstep : ∑ k ∈ range (n + 1), vterm a b (n + 2) (k + 1)
      = (∑ k ∈ range (n + 1), bterm a b (n + 2) (k + 1))
        + b * ∑ k ∈ range (n + 1), bterm a b n k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact vterm_succ a b n k (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hv : vin2 a b (n + 2)
      = (∑ k ∈ range (n + 1), vterm a b (n + 2) (k + 1)) + vterm a b (n + 2) 0 := by
    unfold vin2
    rw [Finset.sum_range_succ' (vterm a b (n + 2)) (n + 2),
      Finset.sum_range_succ (fun k => vterm a b (n + 2) (k + 1)) (n + 1), hvtop]
    ring
  have hb : bin2 a b (n + 2)
      = (∑ k ∈ range (n + 1), bterm a b (n + 2) (k + 1)) + bterm a b (n + 2) 0 := by
    unfold bin2
    rw [Finset.sum_range_succ' (bterm a b (n + 2)) (n + 2),
      Finset.sum_range_succ (fun k => bterm a b (n + 2) (k + 1)) (n + 1), hbtop]
    ring
  rw [hv, hstep, hb, vterm_zero]
  unfold bin2
  ring

/-- **Closed form of the Lucas sequence of the second kind** (`n ≥ 1`):
`V_n(P,Q) = ∑_{k=0}^{⌊n/2⌋} (2 binom(n-k,k) - binom(n-1-k,k)) P^{n-2k} (-Q)^k`. -/
theorem lucasV_closed (P Q : R) (n : ℕ) : lucasV P Q (n + 1) = vin2 P (-Q) (n + 1) := by
  rcases n with _ | n
  · show lucasV P Q 1 = vin2 P (-Q) 1
    simp [vin2, vterm, Finset.sum_range_succ, lucasV]
    ring
  · show lucasV P Q (n + 2) = vin2 P (-Q) (n + 2)
    rw [lucasV_eq_man]
    simp only [man_two_closed, c2_one, c2_two]
    rw [vin2_eq]
    ring

/-- The arithmetic behind the paper's `n/(n-k)` form: absorption plus Pascal.
Stated without subtraction on the right so it holds in `ℕ`. -/
theorem choose_mul_sub_aux (m k : ℕ) (hk : 2 * k ≤ m) :
    m * ((m - k).choose k) + (m - k) * ((m - 1 - k).choose k)
      = 2 * (m - k) * ((m - k).choose k) := by
  obtain ⟨j, hm, hkj⟩ : ∃ j, m = j + k ∧ k ≤ j := ⟨m - k, by omega, by omega⟩
  subst hm
  rw [show j + k - k = j by omega, show j + k - 1 - k = j - 1 by omega]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
    omega
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hj1 : j - 1 + 1 = j := by omega
    have pascal : j.choose (k' + 1) = (j - 1).choose k' + (j - 1).choose (k' + 1) := by
      rw [← hj1]; exact Nat.choose_succ_succ' (j - 1) k'
    have absorb : j * ((j - 1).choose k') = j.choose (k' + 1) * (k' + 1) := by
      rw [← hj1]; exact Nat.add_one_mul_choose_eq (j - 1) k'
    calc (j + (k' + 1)) * j.choose (k' + 1) + j * ((j - 1).choose (k' + 1))
        = j * j.choose (k' + 1) + j.choose (k' + 1) * (k' + 1)
            + j * ((j - 1).choose (k' + 1)) := by ring
      _ = j * j.choose (k' + 1) + j * ((j - 1).choose k')
            + j * ((j - 1).choose (k' + 1)) := by rw [absorb]
      _ = j * j.choose (k' + 1)
            + j * ((j - 1).choose k' + (j - 1).choose (k' + 1)) := by ring
      _ = j * j.choose (k' + 1) + j * j.choose (k' + 1) := by rw [← pascal]
      _ = 2 * j * j.choose (k' + 1) := by ring

/-- **The paper's form of the closed formula for `V_n`** (`n ≥ 1`):
`V_n(P,Q) = n ∑_{k=0}^{⌊n/2⌋} ((-1)^k / (n-k)) binom(n-k,k) P^{n-2k} Q^k`.

Division by `n - k` forces a field of characteristic zero. The sum runs over all of
`range (n+2)`: once `2k > n` the binomial vanishes, which kills the term even where
`n - k = 0` makes the division junk. -/
theorem lucasV_closed_div {K : Type*} [Field K] [CharZero K] (P Q : K) (n : ℕ) :
    lucasV P Q (n + 1)
      = ((n : K) + 1) * ∑ k ∈ range (n + 2),
          (-1) ^ k / ((n + 1 - k : ℕ) : K) * ((n + 1 - k).choose k : K)
            * P ^ (n + 1 - 2 * k) * Q ^ k := by
  rw [lucasV_closed]
  unfold vin2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  unfold vterm
  rw [show n + 1 - 1 - k = n - k by omega, neg_pow]
  rcases Nat.lt_or_ge (n + 1) (2 * k) with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt (show n + 1 - k < k by omega),
      Nat.choose_eq_zero_of_lt (show n - k < k by omega)]
    simp
  · have hne : ((n + 1 - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have keyK : ((n : K) + 1) * ((n + 1 - k).choose k : K)
        + ((n + 1 - k : ℕ) : K) * ((n - k).choose k : K)
        = 2 * ((n + 1 - k : ℕ) : K) * ((n + 1 - k).choose k : K) := by
      have h := choose_mul_sub_aux (n + 1) k hge
      rw [show n + 1 - 1 - k = n - k by omega] at h
      exact_mod_cast congrArg (fun t : ℕ => (t : K)) h
    have hcoef : 2 * ((n + 1 - k).choose k : K) - ((n - k).choose k : K)
        = ((n : K) + 1) / ((n + 1 - k : ℕ) : K) * ((n + 1 - k).choose k : K) := by
      rw [div_mul_eq_mul_div, eq_div_iff hne]
      linear_combination -keyK
    rw [hcoef]
    ring

/-! ### Lucas, Pell and Pell-Lucas numbers -/

/-- **Lucas numbers** `L_n = V_n(1,-1)` (`n ≥ 1`):
`L_n = ∑_{k=0}^{⌊n/2⌋} (2 binom(n-k,k) - binom(n-1-k,k))`. -/
theorem lucasV_one_closed (n : ℕ) :
    lucasV (1 : R) (-1) (n + 1)
      = ∑ k ∈ range (n + 2),
          (2 * ((n + 1 - k).choose k : R) - ((n - k).choose k : R)) := by
  rw [lucasV_closed]
  unfold vin2 vterm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show n + 1 - 1 - k = n - k by omega]
  simp

/-- **Pell numbers** `Pell_n = U_n(2,-1)` (`n ≥ 1`):
`Pell_n = ∑_{k=0}^{⌊n/2⌋} binom(n-k,k) 2^{n-2k}`. -/
theorem lucasU_two_closed (n : ℕ) :
    lucasU (2 : R) (-1) (n + 1)
      = ∑ k ∈ range (n + 1), ((n - k).choose k : R) * 2 ^ (n - 2 * k) := by
  rw [lucasU_closed]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- **Pell-Lucas numbers** `Q_n = V_n(2,-1)` (`n ≥ 1`):
`Q_n = ∑_{k=0}^{⌊n/2⌋} (2 binom(n-k,k) - binom(n-1-k,k)) 2^{n-2k}`. -/
theorem lucasV_two_closed (n : ℕ) :
    lucasV (2 : R) (-1) (n + 1)
      = ∑ k ∈ range (n + 2),
          (2 * ((n + 1 - k).choose k : R) - ((n - k).choose k : R))
            * 2 ^ (n + 1 - 2 * k) := by
  rw [lucasV_closed]
  unfold vin2 vterm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show n + 1 - 1 - k = n - k by omega]
  simp

/-! ### Characteristic polynomial of order 2 -/

/-- Roots `a, b`: `(a - b) · Man(n, (a+b, -ab)) = a^{n+1} - b^{n+1}`. -/
theorem man_roots (a b : R) :
    ∀ n, (a - b) * man (trunc 2 (c2 (a + b) (-(a * b)))) n = a ^ (n + 1) - b ^ (n + 1)
  | 0 => by simp
  | 1 => by
    rw [man_trunc_one 2 (by norm_num), c2_one]
    ring
  | n + 2 => by
    have h1 := man_roots a b (n + 1)
    have h0 := man_roots a b n
    rw [man_two_rec, c2_one, c2_two]
    linear_combination (a + b) * h1 + (-(a * b)) * h0

theorem man_roots_div {K : Type*} [Field K] (a b : K) (hab : a ≠ b) (n : ℕ) :
    man (trunc 2 (c2 (a + b) (-(a * b)))) n = (a ^ (n + 1) - b ^ (n + 1)) / (a - b) := by
  rw [eq_div_iff (sub_ne_zero.mpr hab)]
  linear_combination man_roots a b n

/-- Double root `a`: `Man(n, (2a, -a²)) = (n + 1) a^n`
(the paper writes `(n+1) a^{n+1}` in one place; `a^n` is the correct exponent). -/
theorem man_double_root (a : R) :
    ∀ n, man (trunc 2 (c2 (2 * a) (-(a ^ 2)))) n = ((n : R) + 1) * a ^ n
  | 0 => by simp
  | 1 => by
    rw [man_trunc_one 2 (by norm_num), c2_one]
    push_cast
    ring
  | n + 2 => by
    have h1 := man_double_root a (n + 1)
    have h0 := man_double_root a n
    rw [man_two_rec, c2_one, c2_two, h1, h0]
    push_cast
    ring

/-- `∑_k (-1)^k binom(n-k, k) 2^{n-2k} = n + 1`. -/
theorem sum_choose_two_pow (n : ℕ) :
    ∑ k ∈ range (n + 1), ((n - k).choose k : ℤ) * 2 ^ (n - 2 * k) * (-1) ^ k = n + 1 := by
  have h := man_double_root (1 : ℤ) n
  rw [man_two_closed, c2_one, c2_two] at h
  simpa [bin2, bterm] using h

/-! ## 8. Bernoulli numbers -/

/-- The coefficients `α_i = -1/(i+1)!`. -/
def bernCoeff (i : ℕ) : ℚ := -1 / ((i + 1).factorial : ℚ)

def bernDiv (m : ℕ) : ℚ := bernoulli m / (m.factorial : ℚ)

theorem bern_rec (n : ℕ) :
    bernoulli (n + 1) / ((n + 1).factorial : ℚ)
      = ∑ k ∈ range (n + 1), (-1 / ((n - k + 2).factorial : ℚ)) * (bernoulli k / (k.factorial : ℚ)) := by
  have h := sum_bernoulli (n + 2)
  rw [if_neg (show n + 2 ≠ 1 by omega), Finset.sum_range_succ] at h
  have hc : ((n + 2).choose (n + 1) : ℚ) = (n : ℚ) + 2 := by
    rw [show (n + 2).choose (n + 1) = n + 2 from Nat.choose_succ_self_right (n + 1)]
    norm_num
  rw [hc] at h
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have hB : bernoulli (n + 1)
      = -(∑ k ∈ range (n + 1), ((n + 2).choose k : ℚ) * bernoulli k) / ((n : ℚ) + 2) := by
    rw [eq_div_iff hn2]
    linear_combination h
  have hterm : ∀ k ∈ range (n + 1),
      (-1 / ((n - k + 2).factorial : ℚ)) * (bernoulli k / (k.factorial : ℚ))
        = -(((n + 2).choose k : ℚ) * bernoulli k) / (((n : ℚ) + 2) * ((n + 1).factorial : ℚ)) := by
    intro k hk
    rw [mem_range] at hk
    rw [Nat.cast_choose ℚ (show k ≤ n + 2 by omega), show n + 2 - k = n - k + 2 by omega]
    have hfac : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n + 1).factorial : ℚ) := by
      rw [show (n + 2).factorial = (n + 2) * (n + 1).factorial from Nat.factorial_succ (n + 1)]
      push_cast
      try ring
    rw [hfac]
    have h1 : ((n - k + 2).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (k.factorial : ℚ) ≠ 0 := by positivity
    have h3 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    try ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_neg_distrib, hB, div_div]

theorem bern_man_rec (m : ℕ) :
    bernDiv (m + 1) = ∑ i ∈ range (m + 1), bernCoeff (i + 1) * bernDiv (m - i) := by
  unfold bernDiv bernCoeff
  rw [bern_rec m]
  conv_lhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show m + 1 - 1 - i = m - i by omega, show m - (m - i) + 2 = i + 1 + 1 by omega]

/-- **Bernoulli numbers** (Mathlib convention `B₁ = -1/2`):
`B_n = n! · Man(n, (-1/(i+1)!)_{i ≥ 1})`. -/
theorem bernoulli_eq_man (n : ℕ) : bernoulli n = n.factorial * man bernCoeff n := by
  have key := thm_homogeneous_infinite bernCoeff bernDiv bern_man_rec n
  unfold bernDiv at key
  rw [bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at key
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [← key]
  field_simp

/-! ## 9. Complexity section: `Man(n + m)` -/

def shiftMan (α : ℕ → R) (m t : ℕ) : R := man α (t + m)

def addAux (α : ℕ → R) (m s : ℕ) : R :=
  if s = 0 then man α m else ∑ j ∈ range m, α (s + (j + 1)) * man α (m - (j + 1))

theorem man_add_rec (α : ℕ → R) (m k : ℕ) :
    shiftMan α m (k + 1)
      = addAux α m (k + 1) + ∑ i ∈ range (k + 1), α (i + 1) * shiftMan α m (k - i) := by
  simp only [shiftMan]
  rw [addAux, if_neg (Nat.add_one_ne_zero k)]
  rw [show k + 1 + m = (k + m) + 1 by omega, man_succ, show k + m + 1 = (k + 1) + m by omega]
  conv_lhs => rw [Finset.sum_range_add]
  rw [add_comm (∑ j ∈ range m, α (k + 1 + (j + 1)) * man α (m - (j + 1)))]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show k + m - i = k - i + m by omega]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show k + m - (k + 1 + j) = m - (j + 1) by omega,
      show k + 1 + j + 1 = k + 1 + (j + 1) by omega]

/-- Paper, Section 3:
`Man(n+m) = Man(n) Man(m) + ∑_{i=1}^{n} ∑_{j=1}^{m} α_{i+j} Man(n-i) Man(m-j)`. -/
theorem man_add (α : ℕ → R) (n m : ℕ) :
    man α (n + m) = man α n * man α m
      + ∑ i ∈ range n, ∑ j ∈ range m,
          α (i + 1 + (j + 1)) * man α (n - (i + 1)) * man α (m - (j + 1)) := by
  have key := man_conv α (shiftMan α m) (addAux α m)
    (by simp [shiftMan, addAux]) (man_add_rec α m) n
  simp only [shiftMan] at key
  have e : ∀ i ∈ range n, man α (n - (i + 1)) * addAux α m (i + 1)
      = ∑ j ∈ range m, α (i + 1 + (j + 1)) * man α (n - (i + 1)) * man α (m - (j + 1)) := by
    intro i _
    rw [addAux, if_neg (Nat.add_one_ne_zero i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [key, Finset.sum_range_succ', Finset.sum_congr rfl e, Nat.sub_zero, addAux, if_pos rfl]
  ring

/-- The addition formula for a finite sequence of length `p`:
`Man(n+m) = Man(n) Man(m) + ∑_{i=1}^{p} ∑_{j=1}^{p-i} α_{i+j} Man(n-i) Man(m-j)`.

The index set here is the paper's, not `man_add`'s. The two agree wherever the summand can
be nonzero: `man_add` ranges over `i ≤ n`, `j ≤ m` and relies on `α_{i+j} = 0` past `p`,
while the paper ranges over `i + j ≤ p` and relies on `Man` vanishing at negative
arguments -- which is why this statement needs `manZ`, as the paper's `Man(n-i)` does. -/
theorem man_add_trunc (p : ℕ) (α : ℕ → R) (n m : ℕ) :
    man (trunc p α) (n + m) = man (trunc p α) n * man (trunc p α) m
      + ∑ i ∈ Icc 1 p, ∑ j ∈ Icc 1 (p - i),
          α (i + j) * manZ (trunc p α) ((n : ℤ) - i) * manZ (trunc p α) ((m : ℤ) - j) := by
  have hsub : ∀ a : ℕ, a ≤ n + m + p → Icc 1 a ⊆ Icc 1 (n + m + p) := by
    intro a ha x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  have hZn : ∀ i : ℕ, n < i → manZ (trunc p α) ((n : ℤ) - i) = 0 := fun i hi =>
    manZ_of_neg _ (by omega)
  have hZm : ∀ j : ℕ, m < j → manZ (trunc p α) ((m : ℤ) - j) = 0 := fun j hj =>
    manZ_of_neg _ (by omega)
  have hZn' : ∀ i : ℕ, i ≤ n → manZ (trunc p α) ((n : ℤ) - i) = man (trunc p α) (n - i) := by
    intro i hi
    rw [show (n : ℤ) - i = ((n - i : ℕ) : ℤ) by omega, manZ_natCast]
  have hZm' : ∀ j : ℕ, j ≤ m → manZ (trunc p α) ((m : ℤ) - j) = man (trunc p α) (m - j) := by
    intro j hj
    rw [show (m : ℤ) - j = ((m - j : ℕ) : ℤ) by omega, manZ_natCast]
  -- (1) The paper's sum, with `α` replaced by `trunc p α`, over a square big enough for
  -- both index sets. Terms with `i + j > p` die because `trunc p α` vanishes there.
  have step1 : ∑ i ∈ Icc 1 p, ∑ j ∈ Icc 1 (p - i),
        α (i + j) * manZ (trunc p α) ((n : ℤ) - i) * manZ (trunc p α) ((m : ℤ) - j)
      = ∑ i ∈ Icc 1 (n + m + p), ∑ j ∈ Icc 1 (n + m + p),
        trunc p α (i + j) * manZ (trunc p α) ((n : ℤ) - i)
          * manZ (trunc p α) ((m : ℤ) - j) := by
    have inner : ∀ i ∈ Icc 1 p,
        ∑ j ∈ Icc 1 (p - i), α (i + j) * manZ (trunc p α) ((n : ℤ) - i)
            * manZ (trunc p α) ((m : ℤ) - j)
          = ∑ j ∈ Icc 1 (n + m + p), trunc p α (i + j) * manZ (trunc p α) ((n : ℤ) - i)
            * manZ (trunc p α) ((m : ℤ) - j) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [Finset.sum_congr rfl fun j hj => by
        simp only [Finset.mem_Icc] at hj
        rw [← trunc_of_le α (show i + j ≤ p by omega)]]
      exact Finset.sum_subset (hsub (p - i) (by omega)) fun j hj hjs => by
        simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_Icc, not_and, not_le] at hjs
        rw [trunc_of_lt α (show p < i + j by omega), zero_mul, zero_mul]
    rw [Finset.sum_congr rfl inner]
    exact Finset.sum_subset (hsub p (by omega)) fun i hi his => by
      simp only [Finset.mem_Icc] at hi
      simp only [Finset.mem_Icc, not_and, not_le] at his
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      rw [trunc_of_lt α (show p < i + j by omega), zero_mul, zero_mul]
  -- (2) Shrink the square to `Icc 1 n × Icc 1 m`, where `manZ` becomes `man`. The
  -- discarded terms die because `Man` vanishes at negative arguments.
  have step2 : ∑ i ∈ Icc 1 (n + m + p), ∑ j ∈ Icc 1 (n + m + p),
        trunc p α (i + j) * manZ (trunc p α) ((n : ℤ) - i) * manZ (trunc p α) ((m : ℤ) - j)
      = ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 m,
        trunc p α (i + j) * man (trunc p α) (n - i) * man (trunc p α) (m - j) := by
    rw [← Finset.sum_subset (hsub n (by omega)) fun i hi his => by
      simp only [Finset.mem_Icc] at hi
      simp only [Finset.mem_Icc, not_and, not_le] at his
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hZn i (by omega), mul_zero, zero_mul]]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_Icc] at hi
    rw [← Finset.sum_subset (hsub m (by omega)) fun j hj hjs => by
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_Icc, not_and, not_le] at hjs
      rw [hZm j (by omega), mul_zero]]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    rw [hZn' i hi.2, hZm' j hj.2]
  -- (3) Reindex `Icc 1 n` to `range n`, which is the shape `man_add` produces.
  have step3 : ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 m,
        trunc p α (i + j) * man (trunc p α) (n - i) * man (trunc p α) (m - j)
      = ∑ i ∈ range n, ∑ j ∈ range m,
        trunc p α (i + 1 + (j + 1)) * man (trunc p α) (n - (i + 1))
          * man (trunc p α) (m - (j + 1)) := by
    have hIcc : ∀ K : ℕ, Icc 1 K = Ico 1 (K + 1) := by
      intro K
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc n, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hIcc m, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 1 + i + (1 + j) = i + 1 + (j + 1) by omega, show n - (1 + i) = n - (i + 1) by omega,
      show m - (1 + j) = m - (j + 1) by omega]
  rw [man_add (trunc p α) n m, step1, step2, step3]

/-! ## 10. Partition numbers

Euler's pentagonal number theorem makes `p(n)`, the number of partitions of `n`, a
homogeneous linear recurrence of infinite order, so theorem 2 turns it into a Manaian:
`partCount_eq_man` is the paper's `p(n) = Man(n, α)` with

  `α_i = (-1)^(j-1)` when `2i = j(3j-1)` or `2i = j(3j+1)` for some `j ≥ 1`, else `0`.

`pentCoeff` is that `α` -- minus the `i`-th coefficient of Mathlib's `pentagonalSeries` --
and `pentIdx k` is the paper's index `j_k` of a generalized pentagonal part `k`. Lemma 4
then gives the occurrence-set form `partCount_eq_sum_partitions`, where `occ_term_pentCoeff`
isolates the paper's two observations about a term: only occurrence vectors supported on the
generalized pentagonal numbers contribute, and on those the coefficient product is the sign
`prod_map_pentCoeff`, `∏_k α_k^{o_k} = (-1)^{∑_k (j_k - 1) o_k}`.

The pentagonal recurrence itself is `partCount_rec`, derived from
`partSeries_mul_pentagonalSeries`: the generating series of `p` is the reciprocal of
`∏_m (1 - x^m)`, which is Mathlib's `PowerSeries.pentagonalSeries`. That product identity is
Euler's factorization `∏_m (1 + x^m + x^{2m} + ⋯)(1 - x^m) = 1` of the partition generating
function, with Mathlib's pentagonal number theorem for the other side.
-/

section Partitions

open scoped PowerSeries PowerSeries.WithPiTopology

/-- The paper's `α` for the partition application: minus the `i`-th coefficient of the
pentagonal series `∑_{j ∈ ℤ} (-1)^j x^{j(3j-1)/2}`. -/
noncomputable def pentCoeff (i : ℕ) : ℤ := -PowerSeries.coeff i (PowerSeries.pentagonalSeries ℤ)

/-- The paper's index `j_k` of a generalized pentagonal part `k`: the unique `j ≥ 1` with
`k = j(3j-1)/2` or `k = j(3j+1)/2`. -/
noncomputable def pentIdx (k : ℕ) : ℕ := (Function.invFun pentagonal k).natAbs

theorem pentIdx_pentagonal (j : ℤ) : pentIdx (pentagonal j) = j.natAbs := by
  rw [pentIdx, Function.leftInverse_invFun pentagonal_injective j]

theorem pentCoeff_pentagonal (j : ℤ) :
    pentCoeff (pentagonal j) = -(-1 : ℤ) ^ j.natAbs := by
  rw [pentCoeff, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]

theorem pentCoeff_eq_zero_of_notMem {i : ℕ} (h : i ∉ Set.range pentagonal) :
    pentCoeff i = 0 := by
  rw [pentCoeff, PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h, neg_zero]

/-- `α` at a nonzero generalized pentagonal number is the sign `(-1)^(j-1)` of its index. -/
theorem pentCoeff_pentagonal_sign {j : ℤ} (hj : j ≠ 0) :
    pentCoeff (pentagonal j) = (-1) ^ (j.natAbs - 1) := by
  rw [pentCoeff_pentagonal]
  obtain ⟨t, ht⟩ : ∃ t, j.natAbs = t + 1 :=
    ⟨j.natAbs - 1, by have := Int.natAbs_ne_zero.mpr hj; omega⟩
  rw [ht, Nat.add_sub_cancel, pow_succ]
  ring

/-- `α_k = (-1)^(j_k - 1)`, the paper's sign, for a nonzero generalized pentagonal `k`. -/
theorem pentCoeff_eq_sign {k : ℕ} (hk : k ∈ Set.range pentagonal) (hk0 : k ≠ 0) :
    pentCoeff k = (-1) ^ (pentIdx k - 1) := by
  obtain ⟨j, rfl⟩ := hk
  have hj : j ≠ 0 := by
    rintro rfl
    exact hk0 (by decide)
  rw [pentCoeff_pentagonal_sign hj, pentIdx_pentagonal]

/-! ### The coefficient sequence in the paper's form -/

/-- `α` and `j_·` in the paper's form: if `2i = j(3j-1)` or `2i = j(3j+1)` for some
`j ≥ 1` -- that is, if `i` is the generalized pentagonal number of index `j` -- then
`j_i = j` and `α_i = (-1)^(j-1)`. -/
theorem pentIdx_pentCoeff_of_two_mul {i j : ℕ} (hj : 1 ≤ j)
    (h : 2 * i = j * (3 * j - 1) ∨ 2 * i = j * (3 * j + 1)) :
    pentIdx i = j ∧ pentCoeff i = (-1) ^ (j - 1) := by
  have key : ∃ k : ℤ, k.natAbs = j ∧ pentagonal k = i := by
    rcases h with h | h
    · have h1 : (1 : ℕ) ≤ 3 * j := by omega
      zify [h1] at h
      refine ⟨(j : ℤ), Int.natAbs_natCast j, ?_⟩
      have h2 := two_mul_natCast_pentagonal (j : ℤ)
      have h3 : (pentagonal (j : ℤ) : ℤ) = (i : ℤ) :=
        mul_left_cancel₀ (show (2:ℤ) ≠ 0 by norm_num) (by linear_combination h2 - h)
      exact_mod_cast h3
    · refine ⟨-(j : ℤ), by simp, ?_⟩
      zify at h
      have h2 := two_mul_natCast_pentagonal_neg (j : ℤ)
      have h3 : (pentagonal (-(j : ℤ)) : ℤ) = (i : ℤ) :=
        mul_left_cancel₀ (show (2:ℤ) ≠ 0 by norm_num) (by linear_combination h2 - h)
      exact_mod_cast h3
  obtain ⟨k, hk, rfl⟩ := key
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  exact ⟨by rw [pentIdx_pentagonal, hk], by rw [pentCoeff_pentagonal_sign hk0, hk]⟩

/-- Every generalized pentagonal number is at least its own index in absolute value; this
turns "`i` is not generalized pentagonal" into a finite check. -/
theorem abs_le_pentagonal (j : ℤ) : |j| ≤ (pentagonal j : ℤ) := by
  have h := two_mul_natCast_pentagonal j
  rcases abs_cases j with ⟨habs, hj⟩ | ⟨habs, hj⟩
  · rw [habs]
    rcases eq_or_lt_of_le hj with h0 | h1
    · rw [← h0] at h ⊢
      omega
    · nlinarith [mul_nonneg (show (0:ℤ) ≤ j by linarith) (show (0:ℤ) ≤ j - 1 by linarith)]
  · rw [habs]
    nlinarith [mul_nonneg (show (0:ℤ) ≤ -j by linarith) (show (0:ℤ) ≤ -(3 * j + 1) by linarith)]

theorem notMem_range_pentagonal {i : ℕ}
    (h : ∀ j : ℤ, -(i : ℤ) ≤ j → j ≤ (i : ℤ) → pentagonal j ≠ i) :
    i ∉ Set.range pentagonal := by
  rintro ⟨j, hj⟩
  have hb := abs_le_pentagonal j
  rw [hj, abs_le] at hb
  exact h j hb.1 hb.2 hj

/-! ### The generating series -/

/-- The generating series `∑ p(n) x^n` of the partition function. -/
noncomputable def partSeries : PowerSeries ℤ := Nat.Partition.genFun fun _ _ => (1 : ℤ)

@[simp] theorem coeff_partSeries (n : ℕ) :
    PowerSeries.coeff n partSeries = (Fintype.card n.Partition : ℤ) := by
  rw [partSeries, Nat.Partition.coeff_genFun]
  simp [Finsupp.prod]

/-- Each Euler factor `1 + x^m + x^{2m} + ⋯` is inverse to `1 - x^m`. -/
private theorem one_add_tsum_mul_one_sub (m : ℕ) (hm : m ≠ 0) :
    ((1 : PowerSeries ℤ) + ∑' j : ℕ, PowerSeries.X ^ (m * (j + 1))) *
      (1 - PowerSeries.X ^ m) = 1 := by
  have hc : ((PowerSeries.X : PowerSeries ℤ) ^ m).constantCoeff = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hm]
  have hs : Summable fun i : ℕ => ((PowerSeries.X : PowerSeries ℤ) ^ m) ^ i :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hc
  have hgeo :=
    PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hc
  have hsplit : ∑' i : ℕ, ((PowerSeries.X : PowerSeries ℤ) ^ m) ^ i
      = 1 + ∑' j : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (m * (j + 1)) := by
    rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).2 hs), pow_zero]
    exact congrArg (fun z => 1 + z) (tsum_congr fun j => by rw [← pow_mul])
  rw [← hsplit]
  exact hgeo

/-- **Euler's pentagonal number theorem**, in the form the recurrence needs: the
generating series of `p` is the reciprocal of `∏ (1 - x^m)`. -/
theorem partSeries_mul_pentagonalSeries :
    partSeries * PowerSeries.pentagonalSeries ℤ = 1 := by
  rw [partSeries]
  -- Euler's product, factor by factor: `∏ (1 + x^m + x^{2m} + ⋯)(1 - x^m) = ∏ 1`.
  -- The type is written out so that the `1 • _` of `hasProd_genFun` is elaborated here,
  -- where `one_smul` applies to it.
  have h0 : HasProd (fun i : ℕ => ((1 : PowerSeries ℤ) + ∑' j : ℕ,
        (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
      (Nat.Partition.genFun (fun _ _ => (1 : ℤ)) * PowerSeries.pentagonalSeries ℤ) :=
    (Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))).mul
      (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)
  rw [show (fun i : ℕ => ((1 : PowerSeries ℤ) + ∑' j : ℕ,
        (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
      = fun _ : ℕ => (1 : PowerSeries ℤ) from
    funext fun i => by
      rw [tsum_congr fun j =>
        one_smul ℤ ((PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))]
      exact one_add_tsum_mul_one_sub (i + 1) (Nat.succ_ne_zero i)] at h0
  exact h0.unique hasProd_one

theorem coeff_zero_pentagonalSeries : PowerSeries.coeff 0 (PowerSeries.pentagonalSeries ℤ) = 1 := by
  have h := PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 0
  rw [show pentagonal 0 = 0 from by decide] at h
  simpa using h

/-- Euler's pentagonal recurrence in the shape of theorem 2 (infinite order, homogeneous):
`p(n+1) = ∑_{i=1}^{n+1} α_i p(n+1-i)`. -/
theorem partCount_rec (n : ℕ) :
    (Fintype.card (n + 1).Partition : ℤ)
      = ∑ i ∈ range (n + 1), pentCoeff (i + 1) * (Fintype.card (n - i).Partition : ℤ) := by
  have h0 : PowerSeries.coeff (n + 1) (partSeries * PowerSeries.pentagonalSeries ℤ) = 0 := by
    rw [partSeries_mul_pentagonalSeries]
    simp
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, coeff_zero_pentagonalSeries, mul_one] at h0
  have hrec : (Fintype.card (n + 1).Partition : ℤ)
      = ∑ k ∈ range (n + 1),
          (Fintype.card k.Partition : ℤ) * pentCoeff (n + 1 - k) := by
    have hneg : ∑ k ∈ range (n + 1),
          (Fintype.card k.Partition : ℤ) * pentCoeff (n + 1 - k)
        = -∑ k ∈ range (n + 1), PowerSeries.coeff k partSeries *
            PowerSeries.coeff (n + 1 - k) (PowerSeries.pentagonalSeries ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_partSeries, pentCoeff]
      ring
    rw [hneg, ← coeff_partSeries]
    linarith [h0]
  rw [hrec, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n + 1 - 1 - i = n - i from by omega, show n + 1 - (n - i) = i + 1 from by omega,
    mul_comm]

/-- **The partition function is a Manaian** (the paper's partition application):
`p(n) = Man(n, α)` for the pentagonal `α`. -/
theorem partCount_eq_man (n : ℕ) :
    (Fintype.card n.Partition : ℤ) = man pentCoeff n := by
  have key := thm_homogeneous_infinite pentCoeff
    (fun m => (Fintype.card m.Partition : ℤ)) (fun m => partCount_rec m) n
  rw [key, show Fintype.card (Nat.Partition 0) = 1 from Fintype.card_unique]
  simp

/-! ### The occurrence-set form: a signed multinomial sum -/

theorem prod_map_pow_eq_pow_sum {a : R} (m : Multiset ℕ) (g : ℕ → ℕ) :
    (m.map fun k => a ^ g k).prod = a ^ (m.map g).sum := by
  refine Multiset.induction_on m (by simp) ?_
  intro b s ih
  simp [ih, pow_add]

/-- The paper's `∏_k α_k^{o_k} = (-1)^{∑_k (j_k - 1) o_k}` for an occurrence vector
supported on the generalized pentagonal numbers. -/
theorem prod_map_pentCoeff {n : ℕ} (π : n.Partition)
    (h : ∀ k ∈ π.parts, k ∈ Set.range pentagonal) :
    (π.parts.map pentCoeff).prod = (-1) ^ (π.parts.map fun k => pentIdx k - 1).sum := by
  rw [show π.parts.map pentCoeff = π.parts.map (fun k => (-1 : ℤ) ^ (pentIdx k - 1)) from
    Multiset.map_congr rfl fun k hk => pentCoeff_eq_sign (h k hk) (π.parts_pos hk).ne']
  exact prod_map_pow_eq_pow_sum _ _

/-- An occurrence vector with a part that is not generalized pentagonal contributes `0`. -/
theorem prod_map_pentCoeff_eq_zero {n : ℕ} (π : n.Partition) {k : ℕ} (hk : k ∈ π.parts)
    (h : k ∉ Set.range pentagonal) : (π.parts.map pentCoeff).prod = 0 :=
  Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨k, hk, pentCoeff_eq_zero_of_notMem h⟩)

/-- Lemma 4 applied to the partition function: `p(n) = ∑_{o ∈ OS(n)} binom(Σ o, o) ∏ α_k^{o_k}`. -/
theorem partCount_eq_sum_partitions (n : ℕ) :
    (Fintype.card n.Partition : ℤ)
      = ∑ π : n.Partition, (occMultinomial π : ℤ) * (π.parts.map pentCoeff).prod := by
  rw [partCount_eq_man, man_eq_sum_partitions]

open Classical in
/-- The summand of the occurrence-set form: only the partitions of `n` into generalized
pentagonal parts contribute, and there the coefficient product is the sign
`(-1)^{∑ (j_k - 1) o_k}`. -/
theorem occ_term_pentCoeff {n : ℕ} (π : n.Partition) :
    (occMultinomial π : ℤ) * (π.parts.map pentCoeff).prod
      = if ∀ k ∈ π.parts, k ∈ Set.range pentagonal then
          (occMultinomial π : ℤ) * (-1) ^ (π.parts.map fun k => pentIdx k - 1).sum
        else 0 := by
  split_ifs with h
  · rw [prod_map_pentCoeff π h]
  · push Not at h
    obtain ⟨k, hk, hk'⟩ := h
    rw [prod_map_pentCoeff_eq_zero π hk hk', mul_zero]

/-! ### The table and the illustration `n = 5` of the paper -/

theorem pentCoeff_one : pentCoeff 1 = 1 := by
  simpa using (pentIdx_pentCoeff_of_two_mul (i := 1) (j := 1) (by norm_num) (by norm_num)).2

theorem pentCoeff_two : pentCoeff 2 = 1 := by
  simpa using (pentIdx_pentCoeff_of_two_mul (i := 2) (j := 1) (by norm_num) (by norm_num)).2

theorem pentCoeff_three : pentCoeff 3 = 0 := by
  refine pentCoeff_eq_zero_of_notMem (notMem_range_pentagonal ?_)
  intro j h1 h2
  norm_num at h1 h2
  interval_cases j <;> decide

theorem pentCoeff_four : pentCoeff 4 = 0 := by
  refine pentCoeff_eq_zero_of_notMem (notMem_range_pentagonal ?_)
  intro j h1 h2
  norm_num at h1 h2
  interval_cases j <;> decide

theorem pentCoeff_five : pentCoeff 5 = -1 := by
  simpa using (pentIdx_pentCoeff_of_two_mul (i := 5) (j := 2) (by norm_num) (by norm_num)).2

/-- The table of the paper's partition subsection: the index `j_k` and the coefficient
`α_k = (-1)^(j_k - 1)` of the first generalized pentagonal numbers

```
  k    | 1  2  5  7  12  15  22  26
  j_k  | 1  1  2  2   3   3   4   4
  α_k  | 1  1 -1 -1   1   1  -1  -1
```
-/
theorem pentIdx_pentCoeff_table :
    (pentIdx 1 = 1 ∧ pentCoeff 1 = 1) ∧ (pentIdx 2 = 1 ∧ pentCoeff 2 = 1) ∧
      (pentIdx 5 = 2 ∧ pentCoeff 5 = -1) ∧ (pentIdx 7 = 2 ∧ pentCoeff 7 = -1) ∧
      (pentIdx 12 = 3 ∧ pentCoeff 12 = 1) ∧ (pentIdx 15 = 3 ∧ pentCoeff 15 = 1) ∧
      (pentIdx 22 = 4 ∧ pentCoeff 22 = -1) ∧ (pentIdx 26 = 4 ∧ pentCoeff 26 = -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using pentIdx_pentCoeff_of_two_mul (i := 1) (j := 1) (by norm_num) (by norm_num)
  · simpa using pentIdx_pentCoeff_of_two_mul (i := 2) (j := 1) (by norm_num) (by norm_num)
  · simpa using pentIdx_pentCoeff_of_two_mul (i := 5) (j := 2) (by norm_num) (by norm_num)
  · simpa using pentIdx_pentCoeff_of_two_mul (i := 7) (j := 2) (by norm_num) (by norm_num)
  · simpa using pentIdx_pentCoeff_of_two_mul (i := 12) (j := 3) (by norm_num) (by norm_num)
  · simpa using pentIdx_pentCoeff_of_two_mul (i := 15) (j := 3) (by norm_num) (by norm_num)
  · simpa using pentIdx_pentCoeff_of_two_mul (i := 22) (j := 4) (by norm_num) (by norm_num)
  · simpa using pentIdx_pentCoeff_of_two_mul (i := 26) (j := 4) (by norm_num) (by norm_num)

theorem man_pentCoeff_five : man pentCoeff 5 = 7 := by
  have h1 : man pentCoeff 1 = 1 := by
    rw [man_succ]
    norm_num [pentCoeff_one]
  have h2 : man pentCoeff 2 = 2 := by
    rw [man_succ]
    norm_num [Finset.sum_range_succ, h1, pentCoeff_one, pentCoeff_two]
  have h3 : man pentCoeff 3 = 3 := by
    rw [man_succ]
    norm_num [Finset.sum_range_succ, h1, h2, pentCoeff_one, pentCoeff_two, pentCoeff_three]
  have h4 : man pentCoeff 4 = 5 := by
    rw [man_succ]
    norm_num [Finset.sum_range_succ, h1, h2, h3, pentCoeff_one, pentCoeff_two, pentCoeff_three,
      pentCoeff_four]
  rw [man_succ]
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, pentCoeff_one, pentCoeff_two, pentCoeff_three,
    pentCoeff_four, pentCoeff_five]

/-- The paper's illustration: `p(5) = 7`, through the Manaian of the pentagonal `α`. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  have h := partCount_eq_man 5
  rw [man_pentCoeff_five] at h
  exact_mod_cast h

end Partitions

/-! ## 11. The addition formula, specialized

`man_add` is bilinear in the sequence, so every sequence already identified as a Manaian
inherits an addition formula in which no Manaian appears. The paper records three.
-/

section AdditionApplications

/-- At order `2` the double sum of `man_add` collapses to a single term: `α_{i+j}` is
truncated away as soon as `i + j > 2`, which leaves only the `(0,0)` index of the two
`range` sums. -/
theorem man_add_trunc_two (α : ℕ → R) (n m : ℕ) :
    man (trunc 2 α) (n + 1 + (m + 1))
      = man (trunc 2 α) (n + 1) * man (trunc 2 α) (m + 1)
        + α 2 * man (trunc 2 α) n * man (trunc 2 α) m := by
  rw [man_add]
  congr 1
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos n))]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos m))]
    · rw [trunc_of_le α (le_refl 2)]
      simp
    · intro j _ hj
      rw [trunc_of_lt α (show (2 : ℕ) < 0 + 1 + (j + 1) by omega)]
      ring
  · intro i _ hi
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [trunc_of_lt α (show (2 : ℕ) < i + 1 + (j + 1) by omega)]
    ring

/-- **Honsberger's identity**, as the addition formula at `α = (1, 1)`:
`F_{n+m+3} = F_{n+2} · F_{m+2} + F_{n+1} · F_{m+1}`. -/
theorem fib_add_of_man_add (n m : ℕ) :
    (Nat.fib (n + m + 3) : R)
      = Nat.fib (n + 2) * Nat.fib (m + 2) + Nat.fib (n + 1) * Nat.fib (m + 1) := by
  have h := man_add_trunc_two (fun _ => (1 : R)) n m
  rw [show n + 1 + (m + 1) = n + m + 2 by omega] at h
  rw [← fib_eq_man (R := R) (n + m + 2), ← fib_eq_man (R := R) (n + 1),
    ← fib_eq_man (R := R) (m + 1), ← fib_eq_man (R := R) n, ← fib_eq_man (R := R) m] at h
  rw [show n + m + 2 + 1 = n + m + 3 by omega] at h
  rw [h]
  push_cast
  ring

/-! ### The Bernoulli numbers -/

theorem bernDiv_eq_man (n : ℕ) : bernDiv n = man bernCoeff n := by
  unfold bernDiv
  rw [bernoulli_eq_man]
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- The addition formula at the Bernoulli `α`, in the shape `man_add` delivers it. -/
theorem bernDiv_add (n m : ℕ) :
    bernDiv (n + m) = bernDiv n * bernDiv m
      + ∑ i ∈ range n, ∑ j ∈ range m,
          bernCoeff (i + 1 + (j + 1)) * bernDiv (n - (i + 1)) * bernDiv (m - (j + 1)) := by
  simp only [bernDiv_eq_man]
  exact man_add bernCoeff n m

/-- **An addition formula for the Bernoulli numbers**, the paper's form: the substitution
`r = n - i`, `s = m - j` leaves no shifted index on a Bernoulli number and turns the
coefficient `α_{i+j}` into `-1/(n+m-r-s+1)!`. -/
theorem bernoulli_add (n m : ℕ) :
    bernoulli (n + m) / ((n + m).factorial : ℚ)
      = bernoulli n / (n.factorial : ℚ) * (bernoulli m / (m.factorial : ℚ))
        - ∑ r ∈ range n, ∑ s ∈ range m,
            bernoulli r * bernoulli s /
              (((n + m - r - s + 1).factorial : ℚ) * r.factorial * s.factorial) := by
  have h := bernDiv_add n m
  unfold bernDiv at h
  rw [h, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_range_reflect
    (fun r => ∑ s ∈ range m, bernoulli r * bernoulli s /
      (((n + m - r - s + 1).factorial : ℚ) * r.factorial * s.factorial)) n,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← Finset.sum_range_reflect
    (fun s => bernoulli (n - 1 - i) * bernoulli s /
      (((n + m - (n - 1 - i) - s + 1).factorial : ℚ) * (n - 1 - i).factorial * s.factorial)) m,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show n - (i + 1) = n - 1 - i by omega, show m - (j + 1) = m - 1 - j by omega,
    show n + m - (n - 1 - i) - (m - 1 - j) + 1 = i + 1 + (j + 1) + 1 by omega]
  unfold bernCoeff
  ring

/-! ### The partition function -/

/-- **An addition formula for the partition function**, from `man_add` at the pentagonal
`α`: `p(n+m)` from values of `p` at smaller arguments, the generalized pentagonal signs
being the only coefficients that appear. -/
theorem partCount_add (n m : ℕ) :
    (Fintype.card (n + m).Partition : ℤ)
      = (Fintype.card n.Partition : ℤ) * (Fintype.card m.Partition : ℤ)
        + ∑ i ∈ range n, ∑ j ∈ range m,
            pentCoeff (i + 1 + (j + 1)) * (Fintype.card (n - (i + 1)).Partition : ℤ)
              * (Fintype.card (m - (j + 1)).Partition : ℤ) := by
  simp only [partCount_eq_man]
  exact man_add pentCoeff n m

end AdditionApplications

/-! ## 12. Sequences of order `p ≥ 3`: `p`-bonacci, Narayana, Padovan, Perrin

The paper's subsection on recursive series of `p`-th order. The coefficient sequence is
`(1, …, 1)` of length `p`, modelled as `trunc p (fun _ => 1)`.

`pbonacci_eq_man` is proved by strong induction directly against `manZ_rec`, rather than
by instantiating `thm_homogeneous_order_p` as the paper does: with a single non-zero
initial value the double sum of Theorem 1 has one surviving row, and the direct route
avoids unpacking it. The statement is the paper's.

The paper displays the closed form as a sum over the free entries `o_2, …, o_p`, with
`o_1` eliminated through `∑ k o_k = n`. `pbonacci_eq_sum_partitions` is the same sum
before that change of variables: one multinomial per partition of `n` into parts at
most `p`, i.e. per element of `OS(n, p)`. -/

section PBonacci

/-- On arguments up to `p`, truncating the coefficient sequence at `p` changes nothing:
`Man(m)` only reads `α_1, …, α_m`. -/
theorem man_trunc_eq_of_le (p : ℕ) (α : ℕ → R) (m : ℕ) (hm : m ≤ p) :
    man (trunc p α) m = man α m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp
    | succ n =>
      rw [man_succ, man_succ]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [trunc_of_le α (show i + 1 ≤ p by omega), ih (n - i) (by omega) (by omega)]

/-- `Man(n + 1, (1, 1, …)) = 2^n`: with every coefficient `1` the Manaian counts all the
compositions of `n + 1`. -/
theorem man_one_succ (n : ℕ) : man (fun _ => (1 : R)) (n + 1) = 2 ^ n := by
  induction n with
  | zero =>
    rw [man_succ]
    simp
  | succ n ih =>
    have h := man_succ (fun _ => (1 : R)) (n + 1)
    rw [Finset.sum_range_succ'] at h
    simp only [one_mul, Nat.add_sub_add_right, Nat.sub_zero] at h
    have e := man_succ (fun _ => (1 : R)) n
    simp only [one_mul] at e
    rw [← e, ih] at h
    rw [h, pow_succ]
    ring

/-- **The `p`-bonacci numbers as Manaians**: if `u` has `p - 1` zeros followed by a one,
and every later term is the sum of the `p` terms before it, then
`u(m + p - 1) = Man(m, (1, …, 1))`. At `p = 2` this is `fib_eq_man`. -/
theorem pbonacci_eq_man (p : ℕ) (hp : 1 ≤ p) (u : ℕ → R)
    (h0 : ∀ n, n < p - 1 → u n = 0) (h1 : u (p - 1) = 1)
    (hu : ∀ n, p ≤ n → u n = ∑ i ∈ range p, u (n - (i + 1))) :
    ∀ m, u (m + (p - 1)) = man (trunc p (fun _ => (1 : R))) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [zero_add, h1, man_zero]
    · rw [← manZ_natCast, manZ_rec p _ (m : ℤ) (by omega), hu (m + (p - 1)) (by omega)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [one_mul]
      by_cases hi' : i + 1 ≤ m
      · rw [show m + (p - 1) - (i + 1) = (m - (i + 1)) + (p - 1) by omega,
          ih (m - (i + 1)) (by omega),
          show (m : ℤ) - ((i : ℤ) + 1) = ((m - (i + 1) : ℕ) : ℤ) by omega, manZ_natCast]
      · rw [h0 (m + (p - 1) - (i + 1)) (by omega),
          manZ_of_neg _ (show (m : ℤ) - ((i : ℤ) + 1) < 0 by omega)]

/-- **Closed form of the `p`-bonacci numbers**: `u(m + p - 1)` is the number of
compositions of `m` into parts at most `p`, written as one multinomial per partition of
`m` into such parts -- the paper's sum over `OS(m, p)` with every coefficient `1`. -/
theorem pbonacci_eq_sum_partitions (p : ℕ) (hp : 1 ≤ p) (u : ℕ → R)
    (h0 : ∀ n, n < p - 1 → u n = 0) (h1 : u (p - 1) = 1)
    (hu : ∀ n, p ≤ n → u n = ∑ i ∈ range p, u (n - (i + 1))) (m : ℕ) :
    u (m + (p - 1))
      = ∑ π ∈ (Finset.univ : Finset m.Partition).filter (fun π => ∀ i ∈ π.parts, i ≤ p),
          (occMultinomial π : R) := by
  rw [pbonacci_eq_man p hp u h0 h1 hu m, man_trunc_eq_sum_partitions]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp

/-- Once `p ≥ n + 1` every composition of `n + 1` is allowed, and the `p`-bonacci
Manaian is `2^n`: the paper's remark on the `n = 4` table, where `p = 4` gives the full
`2^3 = 8`. -/
theorem pbonacci_compositions (p n : ℕ) (hn : n + 1 ≤ p) :
    man (trunc p (fun _ => (1 : R))) (n + 1) = 2 ^ n := by
  rw [man_trunc_eq_of_le p _ (n + 1) hn, man_one_succ]

/-- **Addition formula for the `p`-bonacci numbers**: `man_add_trunc` at `α = (1, …, 1)`,
where every coefficient `α_{i+j}` of the double sum is `1`. -/
theorem pbonacci_add (p n m : ℕ) :
    man (trunc p (fun _ => (1 : R))) (n + m)
      = man (trunc p (fun _ => (1 : R))) n * man (trunc p (fun _ => (1 : R))) m
        + ∑ i ∈ Icc 1 p, ∑ j ∈ Icc 1 (p - i),
            manZ (trunc p (fun _ => (1 : R))) ((n : ℤ) - i)
              * manZ (trunc p (fun _ => (1 : R))) ((m : ℤ) - j) := by
  rw [man_add_trunc]
  simp only [one_mul]

/-! ### The tribonacci values used in the paper -/

/-- `Man(4, (1, 1, 1)) = 7 = F^{(3)}(6)`: the `n = 4` table with its row `4` removed. -/
theorem tribonacci_four : man (trunc 3 (fun _ => (1 : R))) 4 = 7 := by
  have h1 : man (trunc 3 (fun _ => (1 : R))) 1 = 1 := by
    have := pbonacci_compositions (R := R) 3 0 (by norm_num)
    norm_num at this
    exact this
  have h2 : man (trunc 3 (fun _ => (1 : R))) 2 = 2 := by
    have := pbonacci_compositions (R := R) 3 1 (by norm_num)
    norm_num at this
    exact this
  have h3 : man (trunc 3 (fun _ => (1 : R))) 3 = 4 := by
    have := pbonacci_compositions (R := R) 3 2 (by norm_num)
    norm_num at this
    exact this
  have r := man_trunc_rec 3 (fun _ => (1 : R)) 4 (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_mul,
    Nat.reduceAdd, Nat.reduceSub] at r
  rw [r, h3, h2, h1]
  norm_num

/-- `Man(6, (1, 1, 1)) = 24 = F^{(3)}(8)`, the value the paper's addition example reaches
at `n = m = 3`. -/
theorem tribonacci_six : man (trunc 3 (fun _ => (1 : R))) 6 = 24 := by
  have h2 : man (trunc 3 (fun _ => (1 : R))) 2 = 2 := by
    have := pbonacci_compositions (R := R) 3 1 (by norm_num)
    norm_num at this
    exact this
  have h3 : man (trunc 3 (fun _ => (1 : R))) 3 = 4 := by
    have := pbonacci_compositions (R := R) 3 2 (by norm_num)
    norm_num at this
    exact this
  have h4 := tribonacci_four (R := R)
  have r5 := man_trunc_rec 3 (fun _ => (1 : R)) 5 (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_mul,
    Nat.reduceAdd, Nat.reduceSub] at r5
  have h5 : man (trunc 3 (fun _ => (1 : R))) 5 = 13 := by
    rw [r5, h4, h3, h2]
    norm_num
  have r6 := man_trunc_rec 3 (fun _ => (1 : R)) 6 (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_mul,
    Nat.reduceAdd, Nat.reduceSub] at r6
  rw [r6, h5, h4, h3]
  norm_num

end PBonacci

/-! ### Other sequences of third order: Narayana, Padovan, Perrin

Each sequence is any `u : ℕ → R` with the stated recurrence and initial values.
`narayana_eq_man` and `padovan_eq_man` compare recurrences and initial values, as the paper does;
`perrin_eq_man` instantiates Theorem 1. The closed forms are proved by Pascal's rule
against the recurrence, not through the occurrence-set form of the Manaian. -/

section ThirdOrder

/-- The finite sequence `(x, y, z)`. -/
def c3 (x y z : R) : ℕ → R
  | 1 => x
  | 2 => y
  | 3 => z
  | _ => 0

@[simp] theorem c3_one (x y z : R) : c3 x y z 1 = x := rfl
@[simp] theorem c3_two (x y z : R) : c3 x y z 2 = y := rfl
@[simp] theorem c3_three (x y z : R) : c3 x y z 3 = z := rfl

theorem man_three_rec (α : ℕ → R) (n : ℕ) :
    man (trunc 3 α) (n + 3) = α 1 * man (trunc 3 α) (n + 2) + α 2 * man (trunc 3 α) (n + 1)
      + α 3 * man (trunc 3 α) n := by
  rw [man_trunc_rec 3 α (n + 3) (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega]

theorem man_three_two (α : ℕ → R) : man (trunc 3 α) 2 = α 1 ^ 2 + α 2 := by
  have h := man_succ (trunc 3 α) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.sub_zero, Nat.sub_self, man_zero, mul_one] at h
  rw [h, man_trunc_one 3 (by norm_num), trunc_of_le α (by norm_num : 1 ≤ 3),
    trunc_of_le α (by norm_num : 2 ≤ 3)]
  ring

/-- Two sequences with the same third order recurrence and the same first three terms are
equal. -/
theorem third_order_unique (x y z : R) (u v : ℕ → R)
    (hu : ∀ n, u (n + 3) = x * u (n + 2) + y * u (n + 1) + z * u n)
    (hv : ∀ n, v (n + 3) = x * v (n + 2) + y * v (n + 1) + z * v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : ∀ n, u n = v n
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | n + 3 => by
    rw [hu, hv, third_order_unique x y z u v hu hv h0 h1 h2 n,
      third_order_unique x y z u v hu hv h0 h1 h2 (n + 1),
      third_order_unique x y z u v hu hv h0 h1 h2 (n + 2)]

/-- **Narayana's cows sequence is a Manaian**: `N(n) = Man(n, (1, 0, 1))`. -/
theorem narayana_eq_man (u : ℕ → R) (h0 : u 0 = 1) (h1 : u 1 = 1) (h2 : u 2 = 1)
    (hu : ∀ n, u (n + 3) = u (n + 2) + u n) (n : ℕ) :
    u n = man (trunc 3 (c3 1 0 1)) n := by
  refine third_order_unique 1 0 1 u _ (fun n => by rw [hu]; ring)
    (fun n => by rw [man_three_rec]; simp) ?_ ?_ ?_ n
  · rw [h0, man_zero]
  · rw [h1, man_trunc_one 3 (by norm_num), c3_one]
  · rw [h2, man_three_two]; simp

/-- Terms of Narayana's sum with `3k > n` vanish, so its range can be extended freely. -/
theorem narayana_sum_extend (n N : ℕ) (hN : n / 3 + 1 ≤ N) :
    ∑ k ∈ range (n / 3 + 1), (n - 2 * k).choose k = ∑ k ∈ range N, (n - 2 * k).choose k := by
  apply Finset.sum_subset (Finset.range_mono hN)
  intro k _ hk
  rw [mem_range] at hk
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem narayana_sum_rec (n : ℕ) :
    ∑ k ∈ range ((n + 3) / 3 + 1), (n + 3 - 2 * k).choose k
      = ∑ k ∈ range ((n + 2) / 3 + 1), (n + 2 - 2 * k).choose k
        + ∑ k ∈ range (n / 3 + 1), (n - 2 * k).choose k := by
  rw [narayana_sum_extend (n + 3) (n + 3 + 1) (by omega),
    narayana_sum_extend (n + 2) (n + 3 + 1) (by omega),
    narayana_sum_extend n (n + 3) (by omega),
    Finset.sum_range_succ' (fun k => (n + 3 - 2 * k).choose k),
    Finset.sum_range_succ' (fun k => (n + 2 - 2 * k).choose k)]
  have key : ∀ k ∈ range (n + 3), (n + 3 - 2 * (k + 1)).choose (k + 1)
      = (n + 2 - 2 * (k + 1)).choose (k + 1) + (n - 2 * k).choose k := by
    intro k _
    by_cases h : 2 * k ≤ n
    · rw [show n + 3 - 2 * (k + 1) = (n - 2 * k) + 1 by omega,
        show n + 2 - 2 * (k + 1) = n - 2 * k by omega, Nat.choose_succ_succ, add_comm]
    · rw [Nat.choose_eq_zero_of_lt (show n + 3 - 2 * (k + 1) < k + 1 by omega),
        Nat.choose_eq_zero_of_lt (show n + 2 - 2 * (k + 1) < k + 1 by omega),
        Nat.choose_eq_zero_of_lt (show n - 2 * k < k by omega)]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib]
  simp only [Nat.choose_zero_right]
  ring

/-- **Closed form of Narayana's sequence**: `N(n) = ∑_{k=0}^{⌊n/3⌋} binom(n - 2k, k)`. -/
theorem narayana_closed (u : ℕ → R) (h0 : u 0 = 1) (h1 : u 1 = 1) (h2 : u 2 = 1)
    (hu : ∀ n, u (n + 3) = u (n + 2) + u n) (n : ℕ) :
    u n = ∑ k ∈ range (n / 3 + 1), ((n - 2 * k).choose k : R) := by
  refine third_order_unique 1 0 1 u
    (fun n => ∑ k ∈ range (n / 3 + 1), ((n - 2 * k).choose k : R))
    (fun n => by rw [hu]; ring) (fun n => ?_) ?_ ?_ ?_ n
  · have h := congrArg (Nat.cast : ℕ → R) (narayana_sum_rec n)
    push_cast at h
    simp only [one_mul, zero_mul, add_zero]
    exact h
  · simp [h0]
  · simp [h1]
  · simp [h2]

/-- `∑_{2a+3b=m} binom(a+b, a)` grouped by the number of parts `s = a + b`, for which
`b = m - 2s`. -/
def sum23 (m : ℕ) : ℕ := ∑ s ∈ range (m + 1), if 2 * s ≤ m then s.choose (m - 2 * s) else 0

theorem sum23_rec (m : ℕ) : sum23 (m + 3) = sum23 (m + 1) + sum23 m := by
  have e1 : sum23 (m + 1)
      = ∑ s ∈ range (m + 3), if 2 * s ≤ m + 1 then s.choose (m + 1 - 2 * s) else 0 := by
    unfold sum23
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro s _ hs
    rw [mem_range] at hs
    rw [if_neg (by omega)]
  have e0 : sum23 m
      = ∑ s ∈ range (m + 3), if 2 * s ≤ m then s.choose (m - 2 * s) else 0 := by
    unfold sum23
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro s _ hs
    rw [mem_range] at hs
    rw [if_neg (by omega)]
  rw [e1, e0, ← Finset.sum_add_distrib]
  unfold sum23
  rw [Finset.sum_range_succ']
  simp only [mul_zero, Nat.zero_le, if_true, Nat.sub_zero, Nat.choose_zero_succ, add_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases Nat.lt_trichotomy (2 * s) (m + 1) with h | h | h
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show m + 3 - 2 * (s + 1) = (m - 2 * s) + 1 by omega,
      show m + 1 - 2 * s = (m - 2 * s) + 1 by omega, Nat.choose_succ_succ, add_comm]
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
      show m + 3 - 2 * (s + 1) = 0 by omega, show m + 1 - 2 * s = 0 by omega]
    simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The pairs `(a, b)` with `2a + 3b = m`: the partitions of `m` into parts `2` and `3`. -/
def pairs23 (m : ℕ) : Finset (ℕ × ℕ) :=
  (range (m + 1) ×ˢ range (m + 1)).filter fun x => 2 * x.1 + 3 * x.2 = m

theorem mem_pairs23 {m : ℕ} {x : ℕ × ℕ} : x ∈ pairs23 m ↔ 2 * x.1 + 3 * x.2 = m := by
  simp only [pairs23, Finset.mem_filter, Finset.mem_product, mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨by omega, by omega⟩, h⟩

/-- Regrouping a sum over `2a + 3b = m` by `s = a + b`. -/
theorem sum_pairs23 {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → ℕ → M) :
    ∑ x ∈ pairs23 m, f (x.1 + x.2) x.2
      = ∑ s ∈ (range (m + 1)).filter (fun s => 2 * s ≤ m ∧ m ≤ 3 * s), f s (m - 2 * s) := by
  refine Finset.sum_nbij' (fun x => x.1 + x.2) (fun s => (3 * s - m, m - 2 * s)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_pairs23] at hx
    simp only [Finset.mem_filter, mem_range]
    omega
  · intro s hs
    simp only [Finset.mem_filter, mem_range] at hs
    rw [mem_pairs23]
    dsimp only
    omega
  · intro x hx
    rw [mem_pairs23] at hx
    ext <;> dsimp only <;> omega
  · intro s hs
    simp only [Finset.mem_filter, mem_range] at hs
    dsimp only
    omega
  · intro x hx
    rw [mem_pairs23] at hx
    rw [show m - 2 * (x.1 + x.2) = x.2 by omega]

theorem sum23_eq_pairs (m : ℕ) : sum23 m = ∑ x ∈ pairs23 m, (x.1 + x.2).choose x.1 := by
  have h : ∑ x ∈ pairs23 m, (x.1 + x.2).choose x.1 = ∑ x ∈ pairs23 m, (x.1 + x.2).choose x.2 :=
    Finset.sum_congr rfl fun x _ => Nat.choose_symm_add
  rw [h, sum_pairs23 m (fun s b => s.choose b), Finset.sum_filter]
  unfold sum23
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : 2 * s ≤ m
  · by_cases h2 : m ≤ 3 * s
    · rw [if_pos h1, if_pos ⟨h1, h2⟩]
    · rw [if_pos h1, if_neg (fun h => h2 h.2), Nat.choose_eq_zero_of_lt (by omega)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

theorem man_c3_eq_sum23 (m : ℕ) : man (trunc 3 (c3 (0 : R) 1 1)) m = (sum23 m : R) := by
  refine third_order_unique 0 1 1 _ (fun m => (sum23 m : R))
    (fun n => by rw [man_three_rec]; simp) (fun n => ?_) ?_ ?_ ?_ m
  · rw [sum23_rec]
    push_cast
    ring
  · simp [sum23]
  · rw [man_trunc_one 3 (by norm_num)]
    simp [sum23, Finset.sum_range_succ]
  · rw [man_three_two]
    simp [sum23, Finset.sum_range_succ]

/-- `Man(m, (0, 1, 1)) = ∑_{2a+3b=m} binom(a+b, a)`: since `α_1 = 0`, only the partitions
into parts `2` and `3` contribute. -/
theorem man_zero_one_one (m : ℕ) :
    man (trunc 3 (c3 (0 : R) 1 1)) m = ∑ x ∈ pairs23 m, ((x.1 + x.2).choose x.1 : R) := by
  rw [man_c3_eq_sum23, sum23_eq_pairs]
  push_cast
  rfl

/-- **The Padovan sequence is a shifted Manaian**: `P(n) = Man(n + 2, (0, 1, 1))`. -/
theorem padovan_eq_man (u : ℕ → R) (h0 : u 0 = 1) (h1 : u 1 = 1) (h2 : u 2 = 1)
    (hu : ∀ n, u (n + 3) = u (n + 1) + u n) (n : ℕ) :
    u n = man (trunc 3 (c3 0 1 1)) (n + 2) := by
  have m1 : man (trunc 3 (c3 (0 : R) 1 1)) 1 = 0 := by
    rw [man_trunc_one 3 (by norm_num), c3_one]
  have m2 : man (trunc 3 (c3 (0 : R) 1 1)) 2 = 1 := by rw [man_three_two]; simp
  have m3 : man (trunc 3 (c3 (0 : R) 1 1)) 3 = 1 := by
    have h := man_three_rec (c3 (0 : R) 1 1) 0
    simpa [m1] using h
  have m4 : man (trunc 3 (c3 (0 : R) 1 1)) 4 = 1 := by
    have h := man_three_rec (c3 (0 : R) 1 1) 1
    simpa [m1, m2] using h
  refine third_order_unique 0 1 1 u (fun n => man (trunc 3 (c3 0 1 1)) (n + 2))
    (fun n => by rw [hu]; ring) (fun n => ?_) (by rw [h0]; exact m2.symm)
    (by rw [h1]; exact m3.symm) (by rw [h2]; exact m4.symm) n
  have h := man_three_rec (c3 (0 : R) 1 1) (n + 2)
  simpa using h

/-- **Closed form of the Padovan sequence**: `P(n) = ∑_{2a+3b=n+2} binom(a+b, a)`. -/
theorem padovan_closed (u : ℕ → R) (h0 : u 0 = 1) (h1 : u 1 = 1) (h2 : u 2 = 1)
    (hu : ∀ n, u (n + 3) = u (n + 1) + u n) (n : ℕ) :
    u n = ∑ x ∈ pairs23 (n + 2), ((x.1 + x.2).choose x.1 : R) := by
  rw [padovan_eq_man u h0 h1 h2 hu, man_zero_one_one]

/-- **The Perrin sequence through Theorem 1**: `R(n) = 3 M(n - 3) + 2 M(n - 2)` for `n ≥ 3`,
with `M(n) = Man(n, (0, 1, 1))`. -/
theorem perrin_eq_man (u : ℕ → R) (h0 : u 0 = 3) (h1 : u 1 = 0) (h2 : u 2 = 2)
    (hu : ∀ n, u (n + 3) = u (n + 1) + u n) (n : ℕ) (hn : 3 ≤ n) :
    u n = 3 * man (trunc 3 (c3 0 1 1)) (n - 3) + 2 * man (trunc 3 (c3 0 1 1)) (n - 2) := by
  have hrec : ∀ m, 3 ≤ m → u m = ∑ i ∈ range 3, c3 (0 : R) 1 1 (i + 1) * u (m - (i + 1)) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, c3_one,
      c3_two, c3_three, zero_mul, one_mul]
    rw [hu, show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega]
  have h := thm_homogeneous_order_p 3 (c3 (0 : R) 1 1) u hrec n hn
  have r := manZ_rec 3 (c3 (0 : R) 1 1) ((n : ℤ) - 2) (by omega)
  have i3 : Icc (3 - 0) 3 = ({3} : Finset ℕ) := by decide
  have i1 : Icc (3 - 2) 3 = ({1, 2, 3} : Finset ℕ) := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, c3_one,
    c3_two, c3_three, zero_mul, one_mul] at r
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, mul_zero,
    Finset.sum_const_zero, add_zero, i3, i1] at h
  rw [Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  simp only [c3_one, c3_two, c3_three, mul_zero, zero_mul, mul_one, zero_add] at h
  rw [← manZ_natCast, ← manZ_natCast, show ((n - 3 : ℕ) : ℤ) = n - 3 by omega,
    show ((n - 2 : ℕ) : ℤ) = n - 2 by omega, h, r]
  push_cast
  ring_nf

/-- The Perrin numbers are the power sums of the roots of `X³ - X - 1`, the roots entering
through their elementary symmetric functions `0, -1, 1`. -/
theorem perrin_eq_power_sum (u : ℕ → R) (h0 : u 0 = 3) (h1 : u 1 = 0) (h2 : u 2 = 2)
    (hu : ∀ n, u (n + 3) = u (n + 1) + u n) (x y z : R) (e1 : x + y + z = 0)
    (e2 : x * y + y * z + z * x = -1) (e3 : x * y * z = 1) (n : ℕ) :
    u n = x ^ n + y ^ n + z ^ n := by
  have hx : x ^ 3 = x + 1 := by linear_combination x ^ 2 * e1 - x * e2 + e3
  have hy : y ^ 3 = y + 1 := by linear_combination y ^ 2 * e1 - y * e2 + e3
  have hz : z ^ 3 = z + 1 := by linear_combination z ^ 2 * e1 - z * e2 + e3
  refine third_order_unique 0 1 1 u (fun n => x ^ n + y ^ n + z ^ n)
    (fun n => by rw [hu]; ring) (fun n => ?_) ?_ ?_ ?_ n
  · linear_combination x ^ n * hx + y ^ n * hy + z ^ n * hz
  · rw [h0]; norm_num
  · rw [h1]; linear_combination -e1
  · rw [h2]; linear_combination -(x + y + z) * e1 + 2 * e2

/-- **Second closed form of the Perrin sequence**, the paper's Girard-Waring form:
`R(n) = n ∑_{2a+3b=n} binom(a+b, a) / (a+b)` for `n ≥ 1`. Proved from `perrin_eq_man`, not
from the Girard-Waring formula, which is not formalized. -/
theorem perrin_closed {K : Type*} [Field K] [CharZero K] (u : ℕ → K) (h0 : u 0 = 3)
    (h1 : u 1 = 0) (h2 : u 2 = 2) (hu : ∀ n, u (n + 3) = u (n + 1) + u n) (n : ℕ)
    (hn : 1 ≤ n) :
    u n = n * ∑ x ∈ pairs23 n, 1 / ((x.1 : K) + x.2) * ((x.1 + x.2).choose x.1 : K) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · rw [h1, show pairs23 1 = ∅ by decide]
      simp
    · rw [h2, show pairs23 2 = {(1, 0)} by decide]
      simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  -- `n = 2a + 3b` splits each term by absorption into `2 binom(a+b, a) + binom(a+b-1, b-1)`
  have split : ∀ x ∈ pairs23 (m + 3),
      ((m + 3 : ℕ) : K) * (1 / ((x.1 : K) + x.2) * ((x.1 + x.2).choose x.1 : K))
        = 2 * ((x.1 + x.2).choose x.1 : K)
          + (if x.2 = 0 then 0 else ((x.1 + x.2 - 1).choose x.1 : K)) := by
    rintro ⟨a, b⟩ hx
    rw [mem_pairs23] at hx
    dsimp only at hx ⊢
    have hs : ((a : K) + b) ≠ 0 := by
      have : a + b ≠ 0 := by omega
      exact_mod_cast this
    rw [← hx]
    cases b with
    | zero =>
      push_cast at hs ⊢
      field_simp
      simp [mul_comm]
    | succ b =>
      have ab : (a + b + 1) * (a + b).choose a = (a + b + 1).choose a * (b + 1) := by
        have := Nat.add_one_mul_choose_eq (a + b) b
        rw [← Nat.choose_symm_add (a := a) (b := b)] at this
        have e := Nat.choose_symm_add (a := a) (b := b + 1)
        rw [← add_assoc] at e
        rw [e]
        exact this
      have ab' : ((a : K) + b + 1) * ((a + b).choose a : K)
          = ((a + b + 1).choose a : K) * (b + 1) := by exact_mod_cast ab
      rw [if_neg (by omega), show a + (b + 1) - 1 = a + b by omega,
        show a + (b + 1) = a + b + 1 by omega]
      push_cast at hs ⊢
      field_simp
      linear_combination -ab'
  -- dropping one part `3` is a bijection from the pairs with `b ≥ 1` to `pairs23 m`
  have shift : ∑ x ∈ pairs23 (m + 3), (if x.2 = 0 then 0 else ((x.1 + x.2 - 1).choose x.1 : K))
      = ∑ x ∈ pairs23 m, ((x.1 + x.2).choose x.1 : K) := by
    have e : ∀ x : ℕ × ℕ, (if x.2 = 0 then 0 else ((x.1 + x.2 - 1).choose x.1 : K))
        = if x.2 ≠ 0 then ((x.1 + x.2 - 1).choose x.1 : K) else 0 := by
      intro x
      split_ifs <;> first | rfl | contradiction
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun x => (x.1, x.2 - 1)) (fun x => (x.1, x.2 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, mem_pairs23] at hx
      rw [mem_pairs23]
      dsimp only
      omega
    · intro x hx
      rw [mem_pairs23] at hx
      rw [Finset.mem_filter, mem_pairs23]
      dsimp only
      omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      ext <;> dsimp only <;> omega
    · intro x _
      rfl
    · intro x hx
      rw [Finset.mem_filter] at hx
      dsimp only
      rw [show x.1 + (x.2 - 1) = x.1 + x.2 - 1 by omega]
  rw [Finset.mul_sum, Finset.sum_congr rfl split, Finset.sum_add_distrib, ← Finset.mul_sum,
    shift, ← man_zero_one_one, ← man_zero_one_one, perrin_eq_man u h0 h1 h2 hu (m + 3) h,
    man_three_rec, show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega]
  simp only [c3_one, c3_two, c3_three]
  ring

end ThirdOrder

/-! ## 13. Theorem 5 without invariance: Bell, Hermite, Legendre

`thm_variable_coefficients_class` is the paper's class-sum proposition. The class sums are
evaluated here through one mechanism, splitting a class on the first step of its paths
(`sum_arrangements_fpath`). The paper does this for Legendre only; for Bell and Hermite it
counts set partitions and matchings instead, and those bijections are not formalized.

`Nat.bell` is Mathlib's, defined by the recurrence. The Hermite (physicists') and Legendre
polynomials are defined by their three-term recurrences, evaluated at a point `x`. -/

section ClassSums

/-! ### The class-sum proposition -/

/-- The paper's `Occ⁻¹(o)` is the set of orderings of `o`. -/
theorem paths_filter_eq_arrangements (n : ℕ) (π : n.Partition) :
    (paths n).filter (fun l : List ℕ => (l : Multiset ℕ) = π.parts) = arrangements π.parts := by
  ext l
  simp only [Finset.mem_filter, mem_arrangements]
  refine ⟨fun h => h.2, fun h => ⟨(mem_paths n l).2 ⟨?_, ?_⟩, h⟩⟩
  · intro x hx
    exact π.parts_pos (by rw [← h]; exact Multiset.mem_coe.mpr hx)
  · rw [← Multiset.sum_coe, h]
    exact π.parts_sum

/-- Grouping a sum over `PATH(n)` by occurrence vector, with no invariance assumed. -/
theorem sum_paths_eq_sum_classes (n : ℕ) (f : List ℕ → R) :
    ∑ l ∈ paths n, f l = ∑ π : n.Partition, ∑ l ∈ arrangements π.parts, f l := by
  have hcover : paths n = (Finset.univ : Finset n.Partition).biUnion
      (fun π => (paths n).filter (fun l : List ℕ => (l : Multiset ℕ) = π.parts)) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hl
      have h := (mem_paths n l).1 hl
      exact ⟨⟨(l : Multiset ℕ), fun {i} hi => h.1 i (Multiset.mem_coe.1 hi),
        by rw [Multiset.sum_coe]; exact h.2⟩, hl, rfl⟩
    · rintro ⟨π, hl, _⟩
      exact hl
  rw [hcover, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun π _ => by rw [paths_filter_eq_arrangements]
  · intro π₁ _ π₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (Nat.Partition.ext (h1.2.symm.trans h2.2))

/-- The class sum `F^Σ(o) = ∑_{k ∈ Occ⁻¹(o)} F^{PATH}(k)`. -/
noncomputable def classSum (F : ℕ → ℕ → R) {n : ℕ} (π : n.Partition) : R :=
  ∑ l ∈ arrangements π.parts, fpath F n l

theorem classSum_eq_sum_occ (F : ℕ → ℕ → R) {n : ℕ} (π : n.Partition) :
    classSum F π
      = ∑ l ∈ (paths n).filter (fun l : List ℕ => (l : Multiset ℕ) = π.parts), fpath F n l := by
  rw [classSum, paths_filter_eq_arrangements]

/-- **Class-sum form of Theorem 5**: no invariance needed,
`u n = u 0 · ∑_{o ∈ OS(n)} F^Σ(o)`. -/
theorem thm_variable_coefficients_class (F : ℕ → ℕ → R) (u : ℕ → R)
    (hu : ∀ n, u (n + 1) = ∑ k ∈ range (n + 1), F (n + 1) (k + 1) * u (n - k)) (n : ℕ) :
    u n = u 0 * ∑ π : n.Partition, classSum F π := by
  rw [thm_variable_coefficients F u hu n, sum_paths_eq_sum_classes]
  rfl

/-- A factor depending only on the occurrence vector leaves the class sum. -/
theorem classSum_factor (F : ℕ → ℕ → R) {n : ℕ} (π : n.Partition) (G : R) (H : List ℕ → R)
    (h : ∀ l ∈ arrangements π.parts, fpath F n l = G * H l) :
    classSum F π = G * ∑ l ∈ arrangements π.parts, H l := by
  rw [classSum, Finset.sum_congr rfl h, Finset.mul_sum]

/-- With `H ≡ 1` the class sum is `binom(Σ o, o) F^{OS}(o)`: the class-sum form contains the
occurrence-set form of Theorem 5. -/
theorem classSum_of_invariant (F : ℕ → ℕ → R) {n : ℕ}
    (hinv : ∀ l l' : List ℕ, l.Perm l' → fpath F n l = fpath F n l') (π : n.Partition) :
    classSum F π = (occMultinomial π : R) * fos F π := by
  rw [classSum_factor F π (fos F π) (fun _ => 1) fun l hl => by
    rw [mul_one]; exact fpath_eq_fos F n hinv π l (mem_arrangements.mp hl)]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_arrangements, ← occMultinomial_eq, mul_comm]

/-- Splitting a class on the first step of its paths. -/
theorem sum_arrangements_fpath (F : ℕ → ℕ → R) {m : Multiset ℕ} (hm : m ≠ 0) (N : ℕ) :
    ∑ l ∈ arrangements m, fpath F N l
      = ∑ a ∈ m.toFinset, F N a * ∑ t ∈ arrangements (m.erase a), fpath F (N - a) t := by
  rw [arrangements_eq_biUnion hm, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => List.cons_injective h), Finset.mul_sum]
    rfl
  · intro a _ b _ hab
    simp only [Function.onFun]
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro l ⟨t, _, rfl⟩ ⟨t', _, h⟩
    exact hab (List.head_eq_of_cons_eq h).symm

theorem fpath_eq_zero (F : ℕ → ℕ → R) (a : ℕ) (ha : ∀ N, F N a = 0) :
    ∀ (N : ℕ) (l : List ℕ), a ∈ l → fpath F N l = 0
  | _, [], h => by simp at h
  | N, b :: t, h => by
    rw [fpath]
    rcases List.mem_cons.mp h with rfl | h
    · rw [ha, zero_mul]
    · rw [fpath_eq_zero F a ha (N - b) t h, mul_zero]

/-- A class containing a step `a` with `F(·, a) = 0` sums to zero. -/
theorem classSum_eq_zero (F : ℕ → ℕ → R) {n : ℕ} (π : n.Partition) (a : ℕ) (ha : a ∈ π.parts)
    (hF : ∀ N, F N a = 0) : classSum F π = 0 := by
  rw [classSum]
  refine Finset.sum_eq_zero fun l hl => fpath_eq_zero F a hF n l ?_
  rw [mem_arrangements] at hl
  rw [← Multiset.mem_coe, hl]
  exact ha

/-! ### Bell numbers -/

/-- Bell's coefficient `F(n, k) = binom(n-1, k-1)`. -/
def bellF (N k : ℕ) : R := ((N - 1).choose (k - 1) : R)

theorem bell_rec_F (n : ℕ) :
    ((n + 1).bell : R) = ∑ k ∈ range (n + 1), bellF (n + 1) (k + 1) * ((n - k).bell : R) := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [bellF]

/-- Theorem 5's path form for the Bell numbers. -/
theorem bell_eq_sum_paths (n : ℕ) : (n.bell : R) = ∑ l ∈ paths n, fpath bellF n l := by
  have h := thm_variable_coefficients (bellF (R := R)) (fun n => (n.bell : R))
    (fun n => bell_rec_F n) n
  simpa using h

theorem bell_fpath_one_two : fpath (bellF (R := R)) 3 [1, 2] = 1 := by
  simp [fpath, bellF]

theorem bell_fpath_two_one : fpath (bellF (R := R)) 3 [2, 1] = 2 := by
  simp [fpath, bellF]

/-- The Bell coefficients are not permutation invariant, so Theorem 5's occurrence-set form
does not apply to them. -/
theorem bell_not_invariant :
    ¬ ∀ l l' : List ℕ, l.Perm l' → fpath (bellF (R := ℤ)) 3 l = fpath bellF 3 l' := by
  intro h
  have := h [1, 2] [2, 1] (List.Perm.swap 2 1 [])
  rw [bell_fpath_one_two, bell_fpath_two_one] at this
  norm_num at this

theorem sum_arrangements_bell (m : Multiset ℕ) (hm : ∀ a ∈ m, 0 < a) :
    ∑ l ∈ arrangements m, fpath (bellF (R := R)) m.sum l = (m.bell : R) := by
  induction m using Multiset.strongInductionOn with
  | _ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [arrangements, fpath]
    · obtain ⟨n, hn⟩ : ∃ n, m.sum = n + 1 := by
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm0
        have h1 := Multiset.le_sum_of_mem ha
        have h2 := hm a ha
        exact ⟨m.sum - 1, by omega⟩
      let p : (n + 1).Partition := ⟨m, fun {i} hi => hm i hi, hn⟩
      have hb : m.bell = ∑ a ∈ m.toFinset, n.choose (a - 1) * (m.erase a).bell :=
        Nat.bell_eq_sum_erase p
      rw [hb, sum_arrangements_fpath _ hm0, hn]
      push_cast
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Multiset.mem_toFinset.mp ha
      have hs : n + 1 - a = (m.erase a).sum := by
        have := Multiset.sum_erase ha'
        omega
      rw [hs, ih (m.erase a) (Multiset.erase_lt.mpr ha')
        (fun b hb => hm b (Multiset.mem_of_mem_erase hb))]
      simp [bellF]

/-- The Bell class sums are Mathlib's `Multiset.bell`. This is proved from the first-step
recurrence both satisfy, not by the paper's bijection with set partitions. -/
theorem classSum_bell {n : ℕ} (π : n.Partition) :
    classSum (bellF (R := R)) π = (π.parts.bell : R) := by
  have h := sum_arrangements_bell (R := R) π.parts (fun a ha => π.parts_pos ha)
  rw [π.parts_sum] at h
  exact h

/-- The class-sum form for the Bell numbers. -/
theorem bell_eq_sum_classes (n : ℕ) : (n.bell : R) = ∑ π : n.Partition, (π.parts.bell : R) := by
  rw [thm_variable_coefficients_class bellF (fun n => (n.bell : R)) (fun n => bell_rec_F n) n]
  simp [classSum_bell]

/-- The closed form of a Bell class sum: `n! / ∏_j (j!)^{o_j} o_j!`, division-free. -/
theorem bell_class_closed {n : ℕ} (π : n.Partition) :
    π.parts.bell * (π.parts.map (fun j => j.factorial)).prod
        * ∏ j ∈ π.parts.toFinset, (π.parts.count j).factorial = n.factorial := by
  have h0 : (0 : ℕ) ∉ π.parts.toFinset := fun h => by
    have := π.parts_pos (Multiset.mem_toFinset.mp h)
    omega
  have h := Multiset.bell_mul_eq π.parts
  rwa [Finset.erase_eq_of_notMem h0, π.parts_sum] at h

/-- The paper's occurrence-set formula `Bell(n) = ∑_o n! / ∏_j (j!)^{o_j} o_j!`. -/
theorem bell_eq_sum_os (n : ℕ) :
    (n.bell : ℚ) = ∑ π : n.Partition, (n.factorial : ℚ)
      / (((π.parts.map (fun j => j.factorial)).prod
          * ∏ j ∈ π.parts.toFinset, (π.parts.count j).factorial : ℕ) : ℚ) := by
  rw [bell_eq_sum_classes]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h := bell_class_closed π
  rw [mul_assoc] at h
  refine eq_div_of_mul_eq (Nat.cast_ne_zero.mpr fun h0 => ?_) (by exact_mod_cast h)
  rw [h0, mul_zero] at h
  exact n.factorial_ne_zero h.symm

/-! ### Variable coefficients supported on steps `1` and `2` -/

theorem sum_of_one_two {m : Multiset ℕ} (h : ∀ a ∈ m, a = 1 ∨ a = 2) :
    m.sum = m.count 1 + 2 * m.count 2 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ih := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    rcases h a (Multiset.mem_cons_self a m) with rfl | rfl
    · simp [ih]
      omega
    · simp [ih]
      omega

theorem eq_replicate_one_two {m : Multiset ℕ} (h : ∀ a ∈ m, a = 1 ∨ a = 2) :
    m = Multiset.replicate (m.count 1) 1 + Multiset.replicate (m.count 2) 2 := by
  ext a
  rw [Multiset.count_add]
  by_cases h1 : a = 1
  · subst h1
    simp [Multiset.count_replicate]
  · by_cases h2 : a = 2
    · subst h2
      simp [Multiset.count_replicate]
    · rw [Multiset.count_eq_zero.mpr (fun ha => by rcases h a ha with rfl | rfl <;> contradiction)]
      simp [Multiset.count_replicate, Ne.symm h1, Ne.symm h2]

/-- Class sums for coefficients supported on `{1, 2}`: any `Φ` satisfying the first-step
recurrence is the class sum of the class with `j` ones and `k` twos. -/
theorem sum_arrangements_two (F : ℕ → ℕ → R) (Φ : ℕ → ℕ → R) (h00 : Φ 0 0 = 1)
    (hΦ : ∀ j k, j + k ≠ 0 → Φ j k
      = (if 0 < j then F (j + 2 * k) 1 * Φ (j - 1) k else 0)
        + (if 0 < k then F (j + 2 * k) 2 * Φ j (k - 1) else 0))
    (m : Multiset ℕ) (hm : ∀ a ∈ m, a = 1 ∨ a = 2) :
    ∑ l ∈ arrangements m, fpath F m.sum l = Φ (m.count 1) (m.count 2) := by
  induction m using Multiset.strongInductionOn with
  | _ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [arrangements, fpath, h00]
    · have hsum := sum_of_one_two hm
      have hne : m.count 1 + m.count 2 ≠ 0 := by
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm0
        have hc := Multiset.count_pos.mpr ha
        rcases hm a ha with rfl | rfl <;> omega
      have hsub : m.toFinset = ({1, 2} : Finset ℕ).filter (fun a => a ∈ m) := by
        ext a
        simp only [Multiset.mem_toFinset, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun ha => ⟨hm a ha, ha⟩, fun h => h.2⟩
      rw [sum_arrangements_fpath F hm0, hsub, Finset.sum_filter,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hΦ _ _ hne]
      have hrest : ∀ b ∈ m, ∀ c ∈ m.erase b, c = 1 ∨ c = 2 :=
        fun b _ c hc => hm c (Multiset.mem_of_mem_erase hc)
      congr 1
      · by_cases h1 : 1 ∈ m
        · have hc : 0 < m.count 1 := Multiset.count_pos.mpr h1
          rw [if_pos h1, if_pos hc]
          have hs : m.sum - 1 = (m.erase 1).sum := by
            have := Multiset.sum_erase h1
            omega
          rw [hs, ih _ (Multiset.erase_lt.mpr h1) (hrest 1 h1), Multiset.count_erase_self,
            Multiset.count_erase_of_ne (by decide : (2 : ℕ) ≠ 1), hsum]
        · have hc : ¬ 0 < m.count 1 := by rw [Multiset.count_pos]; exact h1
          rw [if_neg h1, if_neg hc]
      · by_cases h2 : 2 ∈ m
        · have hc : 0 < m.count 2 := Multiset.count_pos.mpr h2
          rw [if_pos h2, if_pos hc]
          have hs : m.sum - 2 = (m.erase 2).sum := by
            have := Multiset.sum_erase h2
            omega
          rw [hs, ih _ (Multiset.erase_lt.mpr h2) (hrest 2 h2), Multiset.count_erase_self,
            Multiset.count_erase_of_ne (by decide : (1 : ℕ) ≠ 2), hsum]
        · have hc : ¬ 0 < m.count 2 := by rw [Multiset.count_pos]; exact h2
          rw [if_neg h2, if_neg hc]

/-- Partitions of `n` into parts `≤ 2` are indexed by their number `k` of twos. -/
theorem sum_partitions_le_two (n : ℕ) (g : ℕ → ℕ → R) :
    ∑ π : n.Partition,
        (if ∀ a ∈ π.parts, a ≤ 2 then g (π.parts.count 1) (π.parts.count 2) else 0)
      = ∑ k ∈ range (n / 2 + 1), g (n - 2 * k) k := by
  rw [← Finset.sum_filter]
  have h12 : ∀ π : n.Partition, (∀ a ∈ π.parts, a ≤ 2) → ∀ a ∈ π.parts, a = 1 ∨ a = 2 :=
    fun π h a ha => by
      have := π.parts_pos ha
      have := h a ha
      omega
  have hcount : ∀ π : n.Partition, (∀ a ∈ π.parts, a ≤ 2) →
      n = π.parts.count 1 + 2 * π.parts.count 2 := fun π h => by
    rw [← sum_of_one_two (h12 π h), π.parts_sum]
  let mk : ℕ → n.Partition := fun k =>
    if hk : 2 * k ≤ n then
      ⟨Multiset.replicate (n - 2 * k) 1 + Multiset.replicate k 2, fun {i} hi => by
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
        omega, by simp; omega⟩
    else default
  refine Finset.sum_nbij' (fun π => π.parts.count 2) mk ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_univ, true_and,
      Finset.mem_filter] at hπ
    have := hcount π hπ
    simp only [Finset.mem_range]
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    have hk' : 2 * k ≤ n := by omega
    simp only [Finset.mem_univ, true_and,
      Finset.mem_filter, mk, dif_pos hk']
    intro a ha
    simp only [Multiset.mem_add, Multiset.mem_replicate] at ha
    omega
  · intro π hπ
    simp only [Finset.mem_univ, true_and,
      Finset.mem_filter] at hπ
    have hn := hcount π hπ
    have hk' : 2 * π.parts.count 2 ≤ n := by omega
    simp only [mk, dif_pos hk']
    apply Nat.Partition.ext
    simp only
    rw [show n - 2 * π.parts.count 2 = π.parts.count 1 by omega]
    exact (eq_replicate_one_two (h12 π hπ)).symm
  · intro k hk
    simp only [Finset.mem_range] at hk
    have hk' : 2 * k ≤ n := by omega
    simp only [mk, dif_pos hk']
    simp [Multiset.count_replicate]
  · intro π hπ
    simp only [Finset.mem_univ, true_and,
      Finset.mem_filter] at hπ
    have hn := hcount π hπ
    congr 1
    omega

/-- **Theorem 5 for steps `1` and `2`, by class sums.** If `F(·, a) = 0` for `a > 2` and
`Φ` solves the first-step recurrence, then `u n = u 0 · ∑_{k ≤ n/2} Φ(n - 2k, k)`. -/
theorem thm_order_two_classes (F : ℕ → ℕ → R) (u : ℕ → R) (Φ : ℕ → ℕ → R) (h00 : Φ 0 0 = 1)
    (hΦ : ∀ j k, j + k ≠ 0 → Φ j k
      = (if 0 < j then F (j + 2 * k) 1 * Φ (j - 1) k else 0)
        + (if 0 < k then F (j + 2 * k) 2 * Φ j (k - 1) else 0))
    (hF : ∀ N a, 2 < a → F N a = 0)
    (hu : ∀ n, u (n + 1) = ∑ k ∈ range (n + 1), F (n + 1) (k + 1) * u (n - k)) (n : ℕ) :
    u n = u 0 * ∑ k ∈ range (n / 2 + 1), Φ (n - 2 * k) k := by
  rw [thm_variable_coefficients_class F u hu n, ← sum_partitions_le_two]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs with h
  · have h12 : ∀ a ∈ π.parts, a = 1 ∨ a = 2 := fun a ha => by
      have := π.parts_pos ha
      have := h a ha
      omega
    have h' := sum_arrangements_two F Φ h00 hΦ π.parts h12
    rw [π.parts_sum] at h'
    exact h'
  · push_neg at h
    obtain ⟨a, ha, ha2⟩ := h
    exact classSum_eq_zero F π a ha (fun N => hF N a ha2)

/-- A recurrence `u(n) = F(n,1) u(n-1) + F(n,2) u(n-2)` in the form Theorem 5 takes. -/
theorem sum_range_two_support (F : ℕ → ℕ → R) (u : ℕ → R) (hF : ∀ N a, 2 < a → F N a = 0)
    (n : ℕ) :
    ∑ k ∈ range (n + 2), F (n + 2) (k + 1) * u (n + 1 - k)
      = F (n + 2) 1 * u (n + 1) + F (n + 2) 2 * u n := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero (fun k _ => by rw [hF _ _ (by omega), zero_mul])]
  simp only [zero_add, Nat.sub_zero]
  rw [show n + 1 - 1 = n by omega]
  ring

/-! ### Hermite polynomials -/

/-- The physicists' Hermite polynomials, by their three-term recurrence. -/
def hermite (x : R) : ℕ → R
  | 0 => 1
  | 1 => 2 * x
  | n + 2 => 2 * x * hermite x (n + 1) - 2 * ((n + 1 : ℕ) : R) * hermite x n

/-- Hermite's coefficients: `F(n,1) = 2x`, `F(n,2) = -2(n-1)`, `F(n,k) = 0` for `k ≥ 3`. -/
def hermF (x : R) (N k : ℕ) : R :=
  if k = 1 then 2 * x else if k = 2 then -2 * ((N - 1 : ℕ) : R) else 0

theorem hermF_zero (x : R) (N a : ℕ) (ha : 2 < a) : hermF x N a = 0 := by
  simp [hermF, show a ≠ 1 by omega, show a ≠ 2 by omega]

theorem hermite_rec_F (x : R) (n : ℕ) :
    hermite x (n + 1) = ∑ k ∈ range (n + 1), hermF x (n + 1) (k + 1) * hermite x (n - k) := by
  rcases n with _ | n
  · simp [hermite, hermF]
  · rw [sum_range_two_support _ _ (hermF_zero x)]
    simp [hermite, hermF]
    ring

/-- Theorem 5's path form for the Hermite polynomials. -/
theorem hermite_eq_sum_paths (x : R) (n : ℕ) :
    hermite x n = ∑ l ∈ paths n, fpath (hermF x) n l := by
  have h := thm_variable_coefficients (hermF x) (hermite x) (hermite_rec_F x) n
  simpa [hermite] using h

/-- The paper's `S(n, k)` with `n = j + 2k`, defined by the first-step recurrence. The paper
reads it as a number of matchings (not formalized): the largest point is unmatched, or matched to one of the others. -/
def matchNum : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | j + 1, 0 => matchNum j 0
  | 0, k + 1 => (2 * k + 1) * matchNum 0 k
  | j + 1, k + 1 => matchNum j (k + 1) + (j + 2 * k + 2) * matchNum (j + 1) k

/-- `S(j,k) = (j+2k)! / (2^k k! j!)`, division-free. -/
theorem matchNum_mul : ∀ j k : ℕ,
    matchNum j k * (2 ^ k * k.factorial * j.factorial) = (j + 2 * k).factorial
  | 0, 0 => by simp [matchNum]
  | j + 1, 0 => by
    have ih := matchNum_mul j 0
    simp only [matchNum, pow_zero, Nat.factorial_zero, one_mul, mul_zero, add_zero] at ih ⊢
    rw [Nat.factorial_succ]
    calc matchNum j 0 * ((j + 1) * j.factorial)
        = (j + 1) * (matchNum j 0 * j.factorial) := by ring
      _ = (j + 1) * j.factorial := by rw [ih]
  | 0, k + 1 => by
    have ih := matchNum_mul 0 k
    simp only [matchNum, Nat.factorial_zero, mul_one, zero_add] at ih ⊢
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1),
      Nat.factorial_succ (2 * k), ← ih, Nat.factorial_succ k, pow_succ]
    ring
  | j + 1, k + 1 => by
    have ih1 := matchNum_mul j (k + 1)
    have ih2 := matchNum_mul (j + 1) k
    simp only [matchNum]
    have e1 : (j + 2 * (k + 1)).factorial = (j + 2 * k + 2) * (j + 1 + 2 * k).factorial := by
      rw [show j + 2 * (k + 1) = (j + 1 + 2 * k) + 1 by ring, Nat.factorial_succ]
      ring_nf
    have e2 : (j + 1 + 2 * (k + 1)).factorial
        = (j + 2 * k + 3) * (j + 2 * (k + 1)).factorial := by
      rw [show j + 1 + 2 * (k + 1) = (j + 2 * (k + 1)) + 1 by ring, Nat.factorial_succ]
      ring_nf
    rw [e2]
    calc (matchNum j (k + 1) + (j + 2 * k + 2) * matchNum (j + 1) k)
          * (2 ^ (k + 1) * (k + 1).factorial * (j + 1).factorial)
        = (j + 1) * (matchNum j (k + 1) * (2 ^ (k + 1) * (k + 1).factorial * j.factorial))
          + (j + 2 * k + 2) * (2 * (k + 1))
            * (matchNum (j + 1) k * (2 ^ k * k.factorial * (j + 1).factorial)) := by
          rw [Nat.factorial_succ j, Nat.factorial_succ k, pow_succ]
          ring
      _ = (j + 2 * k + 3) * (j + 2 * (k + 1)).factorial := by
          rw [ih1, ih2, e1]
          ring

/-- The Hermite class sum: `(2x)^j (-2)^k S(j,k)`. -/
def hermPhi (x : R) (j k : ℕ) : R := (2 * x) ^ j * (-2) ^ k * (matchNum j k : R)

theorem hermPhi_rec (x : R) (j k : ℕ) (hjk : j + k ≠ 0) :
    hermPhi x j k
      = (if 0 < j then hermF x (j + 2 * k) 1 * hermPhi x (j - 1) k else 0)
        + (if 0 < k then hermF x (j + 2 * k) 2 * hermPhi x j (k - 1) else 0) := by
  rcases j with _ | j <;> rcases k with _ | k
  · simp at hjk
  · simp only [hermPhi, hermF, matchNum, lt_irrefl, ite_false, zero_add, Nat.succ_pos,
      ite_true, Nat.add_sub_cancel]
    norm_num
    ring
  · simp only [hermPhi, hermF, matchNum, lt_irrefl, ite_false, add_zero, Nat.succ_pos,
      ite_true, Nat.add_sub_cancel]
    ring
  · simp only [hermPhi, hermF, matchNum, Nat.succ_pos, ite_true, Nat.add_sub_cancel]
    norm_num
    ring

/-- The class-sum form for the Hermite polynomials. -/
theorem hermite_eq_sum_classes (x : R) (n : ℕ) :
    hermite x n = ∑ k ∈ range (n / 2 + 1),
      (2 * x) ^ (n - 2 * k) * (-2) ^ k * (matchNum (n - 2 * k) k : R) := by
  have h := thm_order_two_classes (hermF x) (hermite x) (hermPhi x) (by simp [hermPhi, matchNum])
    (hermPhi_rec x) (fun N a ha => hermF_zero x N a ha) (hermite_rec_F x) n
  simpa [hermite, hermPhi] using h

/-- The classical explicit formula `H_n = n! ∑_m (-1)^m (2x)^{n-2m} / (m! (n-2m)!)`. -/
theorem hermite_explicit {K : Type*} [Field K] [CharZero K] (x : K) (n : ℕ) :
    hermite x n = n.factorial * ∑ k ∈ range (n / 2 + 1),
      (-1) ^ k * (2 * x) ^ (n - 2 * k) / (k.factorial * (n - 2 * k).factorial) := by
  rw [hermite_eq_sum_classes, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 * k := ⟨n - 2 * k, by omega⟩
  rw [show j + 2 * k - 2 * k = j by omega]
  have hm := matchNum_mul j k
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hj0 : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hm' : (matchNum j k : K) = (j + 2 * k).factorial / (2 ^ k * k.factorial * j.factorial) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero k two_ne_zero) hk0) hj0)]
    exact_mod_cast hm
  rw [hm', show (-2 : K) ^ k = (-1) ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
  field_simp

theorem hermite_four (x : R) : hermite x 4 = 16 * x ^ 4 - 48 * x ^ 2 + 12 := by
  simp [hermite]
  ring

theorem matchNum_four : matchNum 4 0 = 1 ∧ matchNum 2 1 = 6 ∧ matchNum 0 2 = 3 := by
  simp [matchNum]

/-! ### Legendre polynomials -/

variable {K : Type*} [Field K] [CharZero K]

/-- The Legendre polynomials, by Bonnet's recurrence `n P_n = (2n-1) x P_{n-1} - (n-1) P_{n-2}`. -/
def legendre (x : K) : ℕ → K
  | 0 => 1
  | 1 => x
  | n + 2 => ((2 * (n : K) + 3) * x * legendre x (n + 1) - ((n : K) + 1) * legendre x n)
      / ((n : K) + 2)

/-- Legendre's coefficients: `F(n,1) = (2n-1)x/n`, `F(n,2) = -(n-1)/n`. -/
def legF (x : K) (N k : ℕ) : K :=
  if k = 1 then (2 * (N : K) - 1) / N * x else if k = 2 then -((N : K) - 1) / N else 0

omit [CharZero K] in
theorem legF_zero (x : K) (N a : ℕ) (ha : 2 < a) : legF x N a = 0 := by
  simp [legF, show a ≠ 1 by omega, show a ≠ 2 by omega]

theorem legendre_rec_F (x : K) (n : ℕ) :
    legendre x (n + 1) = ∑ k ∈ range (n + 1), legF x (n + 1) (k + 1) * legendre x (n - k) := by
  rcases n with _ | n
  · simp [legendre, legF]
    ring
  · rw [sum_range_two_support _ _ (legF_zero x)]
    simp only [legendre, legF, ite_true, show (2 : ℕ) ≠ 1 by decide, ite_false]
    have h : ((n : K) + 2) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    have h' : ((n : K) + 1 + 1) ≠ 0 := by exact_mod_cast (show n + 1 + 1 ≠ 0 by omega)
    push_cast
    field_simp
    ring

/-- Theorem 5's path form for the Legendre polynomials. -/
theorem legendre_eq_sum_paths (x : K) (n : ℕ) :
    legendre x n = ∑ l ∈ paths n, fpath (legF x) n l := by
  have h := thm_variable_coefficients (legF x) (legendre x) (legendre_rec_F x) n
  simpa [legendre] using h

/-- The Legendre class sum `T(j,k) = (2j+2k)! / (2^{j+2k} j! k! (j+k)!)`. -/
def legT (j k : ℕ) : K :=
  ((2 * j + 2 * k).factorial : K) / (2 ^ (j + 2 * k) * j.factorial * k.factorial
    * (j + k).factorial)

def legPhi (x : K) (j k : ℕ) : K := (-1) ^ k * x ^ j * legT j k

theorem legPhi_rec (x : K) (j k : ℕ) (hjk : j + k ≠ 0) :
    legPhi x j k
      = (if 0 < j then legF x (j + 2 * k) 1 * legPhi x (j - 1) k else 0)
        + (if 0 < k then legF x (j + 2 * k) 2 * legPhi x j (k - 1) else 0) := by
  have hf : ∀ m : ℕ, (m.factorial : K) ≠ 0 := fun m => Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rcases j with _ | j <;> rcases k with _ | k
  · simp at hjk
  · -- j = 0
    have h1 : (k : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    have h2 : 2 * (k : K) + 1 + 1 ≠ 0 := by exact_mod_cast (show 2 * k + 1 + 1 ≠ 0 by omega)
    have h3 := hf k
    simp only [legPhi, legT, legF, lt_irrefl, ite_false, zero_add, Nat.succ_pos, ite_true,
      Nat.add_sub_cancel, show (2 : ℕ) ≠ 1 by decide, mul_zero, add_zero, zero_mul]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ (2 * k + 1),
      Nat.factorial_succ (2 * k), Nat.factorial_succ k]
    push_cast
    field_simp
    ring
  · -- k = 0
    have h1 : (j : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    have h3 := hf j
    simp only [legPhi, legT, legF, lt_irrefl, ite_false, add_zero, Nat.succ_pos, ite_true,
      Nat.add_sub_cancel, mul_zero, zero_mul, pow_zero, one_mul, Nat.factorial_zero,
      Nat.cast_one, mul_one]
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ (2 * j + 1),
      Nat.factorial_succ (2 * j), Nat.factorial_succ j]
    push_cast
    field_simp
    ring
  · have h1 : (j : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    have h2 : (k : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    have h3 : (j : K) + k + 1 + 1 ≠ 0 := by exact_mod_cast (show j + k + 1 + 1 ≠ 0 by omega)
    have h4 : (j : K) + 1 + 2 * (k + 1) ≠ 0 := by
      exact_mod_cast (show j + 1 + 2 * (k + 1) ≠ 0 by omega)
    have h5 := hf j
    have h6 := hf k
    have h7 := hf (j + k + 1)
    simp only [legPhi, legT, legF, Nat.succ_pos, ite_true, Nat.add_sub_cancel,
      show (2 : ℕ) ≠ 1 by decide, ite_false]
    rw [show 2 * (j + 1) + 2 * (k + 1) = (2 * j + 2 * k + 2) + 1 + 1 by ring,
      show 2 * j + 2 * (k + 1) = 2 * j + 2 * k + 2 by ring,
      show 2 * (j + 1) + 2 * k = 2 * j + 2 * k + 2 by ring,
      show j + 1 + (k + 1) = (j + k + 1) + 1 by ring,
      show j + (k + 1) = j + k + 1 by ring,
      show j + 1 + k = j + k + 1 by ring,
      Nat.factorial_succ (2 * j + 2 * k + 2 + 1), Nat.factorial_succ (2 * j + 2 * k + 2),
      Nat.factorial_succ (j + k + 1), Nat.factorial_succ j, Nat.factorial_succ k]
    push_cast
    field_simp
    ring

/-- The class-sum form for the Legendre polynomials. -/
theorem legendre_eq_sum_classes (x : K) (n : ℕ) :
    legendre x n = ∑ k ∈ range (n / 2 + 1), (-1) ^ k * x ^ (n - 2 * k) * legT (n - 2 * k) k := by
  have h := thm_order_two_classes (legF x) (legendre x) (legPhi x) (by simp [legPhi, legT])
    (legPhi_rec x) (fun N a ha => legF_zero x N a ha) (legendre_rec_F x) n
  simpa [legendre, legPhi] using h

/-- The classical explicit formula `P_n = 2^{-n} ∑_m (-1)^m binom(n,m) binom(2n-2m,n) x^{n-2m}`. -/
theorem legendre_explicit (x : K) (n : ℕ) :
    legendre x n = (1 / 2 ^ n) * ∑ k ∈ range (n / 2 + 1),
      (-1) ^ k * (n.choose k : K) * ((2 * n - 2 * k).choose n : K) * x ^ (n - 2 * k) := by
  rw [legendre_eq_sum_classes, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 * k := ⟨n - 2 * k, by omega⟩
  rw [show j + 2 * k - 2 * k = j by omega,
    show 2 * (j + 2 * k) - 2 * k = 2 * j + 2 * k by omega,
    Nat.cast_choose K (show k ≤ j + 2 * k by omega),
    Nat.cast_choose K (show j + 2 * k ≤ 2 * j + 2 * k by omega),
    show j + 2 * k - k = j + k by omega,
    show 2 * j + 2 * k - (j + 2 * k) = j by omega, legT]
  have hf : ∀ m : ℕ, (m.factorial : K) ≠ 0 := fun m => Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have h1 := hf j
  have h2 := hf k
  have h3 := hf (j + k)
  have h4 := hf (j + 2 * k)
  field_simp

theorem legendre_four (x : K) : legendre x 4 = (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8 := by
  simp [legendre]
  field_simp
  ring

end ClassSums

end Manaian

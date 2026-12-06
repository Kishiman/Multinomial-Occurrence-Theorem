/-
Copyright (c) 2026 Fares Manai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fares Manai
-/

/-
Axiom audit for the formalization.

Run from the project root:

    lake env lean AxiomAudit.lean

Every name below should report `[propext, Classical.choice, Quot.sound]` — Lean's three
standard axioms — and nothing else. In particular no result carries `sorryAx`: the
counting lemma `card_paths_with_parts` is proved, not assumed.

This file is deliberately not imported by `MOS.lean`, so it is not part of the library
build; it is a check you run, not a module.
-/
import MOS.MultinomialOccurrence

open Manaian

-- Lemma 3, the counting lemma
#print axioms Manaian.card_arrangements
#print axioms Manaian.card_paths_with_parts
-- The grouping of a path sum by occurrence vector, and Lemma 4 derived from it
#print axioms Manaian.sum_paths_eq_sum_partitions
#print axioms Manaian.man_eq_sum_partitions
#print axioms Manaian.man_trunc_eq_sum_partitions

-- Lemma 1
#print axioms Manaian.man_eq_sum_paths
#print axioms Manaian.man_trunc_eq_sum_paths

-- Theorems 1-5
#print axioms Manaian.thm_homogeneous_order_p
#print axioms Manaian.thm_nonhomogeneous_order_p
#print axioms Manaian.thm_homogeneous_infinite
#print axioms Manaian.thm_nonhomogeneous_infinite
#print axioms Manaian.thm_variable_coefficients
#print axioms Manaian.fpath_eq_fos
#print axioms Manaian.thm_variable_coefficients_os

-- Applications
#print axioms Manaian.second_order
#print axioms Manaian.man_two_closed
#print axioms Manaian.fib_eq_man
#print axioms Manaian.fib_eq_sum_choose
#print axioms Manaian.lucasU_eq_man
#print axioms Manaian.lucasU_closed
#print axioms Manaian.lucasV_eq_man
#print axioms Manaian.lucasV_closed
#print axioms Manaian.lucasV_closed_div
#print axioms Manaian.lucasV_one_closed
#print axioms Manaian.lucasU_two_closed
#print axioms Manaian.lucasV_two_closed
#print axioms Manaian.man_roots
#print axioms Manaian.man_roots_div
#print axioms Manaian.man_double_root
#print axioms Manaian.sum_choose_two_pow
#print axioms Manaian.bernoulli_eq_man
#print axioms Manaian.man_add
#print axioms Manaian.man_add_trunc

-- Partition numbers
#print axioms Manaian.partSeries_mul_pentagonalSeries
#print axioms Manaian.partCount_rec
#print axioms Manaian.partCount_eq_man
#print axioms Manaian.partCount_eq_sum_partitions
#print axioms Manaian.prod_map_pentCoeff
#print axioms Manaian.prod_map_pentCoeff_eq_zero
#print axioms Manaian.occ_term_pentCoeff
#print axioms Manaian.pentIdx_pentCoeff_of_two_mul
#print axioms Manaian.pentIdx_pentCoeff_table
#print axioms Manaian.card_partition_five

-- Sequences of order p ≥ 3: the p-bonacci numbers
#print axioms Manaian.pbonacci_eq_man
#print axioms Manaian.pbonacci_eq_sum_partitions
#print axioms Manaian.pbonacci_compositions
#print axioms Manaian.pbonacci_add
#print axioms Manaian.tribonacci_four
#print axioms Manaian.tribonacci_six

module

import QSeriesLib.Algebra.Ring.Parity
import QSeriesLib.Data.Fin.Tuple.Basic
import QSeriesLib.Data.Fin.Tuple.Finset
import QSeriesLib.NumberTheory.HJO.Basic
public import QSeriesLib.NumberTheory.HJO.SumToSum.Basic
import QSeriesLib.NumberTheory.HJO.SumToSum.Meta
import QSeriesLib.NumberTheory.QTheory.Basic
import QSeriesLib.Tactic.Attr.Register
public meta import QSeriesLib.Tactic.ReduceNatFin -- shake: keep
import QSeriesLib.Tactic.ReduceNatFin
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Sum-to-sum identities for small cases
-/

@[expose] public section

open Fin Finset Fintype Polynomial NumericalSemigroup

namespace HJO.SumToSum.ThreeOne

section tactics

/-- Usage: see `lhs_four`. -/
elab "lhs_tac₃₁" re:ident : tactic => do Lean.Elab.Tactic.evalTactic <| ←
`(tacticSeq|
rw [lhs_eq_lhs']
simp_rw [← $re, lhs', lhsSupport', sum_piFinset_fin_succ, sum_piFinset_fin_zero,
  reduce_tail, reduce_bound, Matrix.cons_val, Matrix.empty_eq elim0, Matrix.Fin.cons_vecEmpty,
  Matrix.Fin.cons_vecCons])

/-- Usage: see `rhs_four`. -/
elab "rhs_tac₃₁" : tactic => do Lean.Elab.Tactic.evalTactic <| ←
`(tacticSeq|
rw [finsum_eq_sum_of_support_subset _ (support_rhsTerm_of_antitone ..)]
simp only [sum_piFinset_fin_succ, sum_piFinset_fin_zero, reduce_tail, rhsTerm_succ,
  sum_univ_succ, sum_univ_zero, add_zero, prod_univ_succ, prod_univ_zero, mul_one,
  reduceNatFin, Matrix.cons_val, Matrix.empty_eq, Matrix.Fin.cons_vecEmpty, Matrix.Fin.cons_vecCons,
  ← add_assoc, ← add_sub_assoc, ← mul_assoc])

end tactics

section small_cases

theorem lhs_one : ∑ᶠ m, lhsTerm (k := 0) ![] (finspan {3, 1}).gaps m = 1 := by
  simp [lhs_eq_lhs' 0, lhs', lhsSupport', lhsReparam_eq, qReparam]

theorem rhs_one : ∑ᶠ m, rhsTerm (k := 0) ![] m = 1 := by
  rw [finsum_eq_single _ 0 (by simp [Matrix.empty_eq])]
  simp [rhsTerm]

theorem one : Conjecture (k := 0) ![] := by
  rw [Conjecture, lhs_one, rhs_one]

theorem qReparam_four (n₁ n₂ r₁ : ℕ) :
    qReparam (k := 1) ![r₁] ![n₁, n₂] =
    n₁ ^ 2 + n₂ ^ 2 + r₁ ^ 2 + n₁ * n₂ - n₁ * r₁ := by
  rw [← Q_reindex_eq_qReparam, Q_three_four]
  simp

theorem lhsReparam_four (n₁ n₂ r₁ : ℕ) :
    lhsReparam (k := 1) ![r₁] ![n₁, n₂] =
    X ^ (n₁ ^ 2 + n₂ ^ 2 + r₁ ^ 2 + n₁ * n₂ - n₁ * r₁ : ℤ).toNat *
      qChoose X r₁ n₁ * qChoose X r₁ n₂ := by
  rw [← qReparam_four, lhsReparam_succ]
  simp [mul_right_comm]

theorem lhs_four (r₁ : ℕ) :
    ∑ᶠ m, lhsTerm (k := 1) ![r₁] (finspan {3, 3 * 1 + 1}).gaps m =
    ∑ n₁ ∈ range (r₁ + 1), ∑ n₂ ∈ range (r₁ + 1),
      X ^ (n₁ ^ 2 + n₂ ^ 2 + r₁ ^ 2 + n₁ * n₂ - n₁ * r₁ : ℤ).toNat *
      qChoose X r₁ n₁ * qChoose X r₁ n₂ := by
  lhs_tac₃₁ lhsReparam_four

theorem rhs_four (r₁ : ℕ) :
    ∑ᶠ m, rhsTerm (k := 1) ![r₁] m =
    ∑ m₁ ∈ range (2 * r₁ + 1), X ^ (r₁ ^ 2 + m₁ ^ 2 - r₁ * m₁) * qChoose X (2 * r₁) m₁ := by
  rhs_tac₃₁

theorem four_iff (r₁ : ℕ) :
    Conjecture (k := 1) ![r₁] ↔
    ∑ n₁ ∈ range (r₁ + 1), ∑ n₂ ∈ range (r₁ + 1),
      (X (R := ℕ) ^ (n₁ ^ 2 + n₂ ^ 2 + r₁ ^ 2 + n₁ * n₂ - n₁ * r₁ : ℤ).toNat) *
      qChoose X r₁ n₁ * qChoose X r₁ n₂ =
    ∑ m₁ ∈ range (2 * r₁ + 1),
      X ^ (r₁ ^ 2 + m₁ ^ 2 - r₁ * m₁) * qChoose X (2 * r₁) m₁ := by
  rw [Conjecture, lhs_four, rhs_four]

theorem qReparam_seven (n₁ n₄ n₂ n₅ r₁ r₂ : ℕ) :
    qReparam (k := 2) ![r₁, r₂] ![n₁, n₄, n₂, n₅] =
    n₁ ^ 2 + n₂ ^ 2 + n₄ ^ 2 + n₅ ^ 2 + r₂ ^ 2 + r₁ ^ 2 +
    n₁ * n₂ - n₁ * r₂ + n₂ * n₄ + n₄ * n₅ - n₄ * r₁ - n₂ * r₁ := by
  rw [← Q_reindex_eq_qReparam, Q_three_seven]
  simp

theorem lhsReparam_seven (n₁ n₄ n₂ n₅ r₁ r₂ : ℕ) :
    lhsReparam (k := 2) ![r₁, r₂] ![n₁, n₄, n₂, n₅] =
    X ^ (n₁ ^ 2 + n₂ ^ 2 + n₄ ^ 2 + n₅ ^ 2 + r₂ ^ 2 + r₁ ^ 2 +
        n₁ * n₂ - n₁ * r₂ + n₂ * n₄ + n₄ * n₅ - n₄ * r₁ - n₂ * r₁ : ℤ).toNat *
      qChoose X n₅ n₂ * qChoose X r₂ n₅ *
      qChoose X r₂ n₁ * extendedQChoose X (r₁ - n₁) (n₄ - n₁) := by
  rw [← qReparam_seven, lhsReparam_succ]
  simp

theorem lhs_seven (r₁ r₂ : ℕ) :
    ∑ᶠ m, lhsTerm (k := 2) ![r₁, r₂] (finspan {3, 3 * 2 + 1}).gaps m =
    ∑ n₁ ∈ range (r₂ + 1), ∑ n₄ ∈ range (r₁ + 1),
    ∑ n₂ ∈ range (r₂ + 1), ∑ n₅ ∈ range (r₂ + 1),
      X ^ (n₁ ^ 2 + n₂ ^ 2 + n₄ ^ 2 + n₅ ^ 2 + r₂ ^ 2 + r₁ ^ 2 +
        n₁ * n₂ - n₁ * r₂ + n₂ * n₄ + n₄ * n₅ - n₄ * r₁ - n₂ * r₁ : ℤ).toNat *
      qChoose X n₅ n₂ * qChoose X r₂ n₅ *
      qChoose X r₂ n₁ * extendedQChoose X (r₁ - n₁) (n₄ - n₁) := by
  lhs_tac₃₁ lhsReparam_seven

theorem rhs_seven {r₁ r₂ : ℕ} (hr : r₂ ≤ r₁) :
    ∑ᶠ m, rhsTerm (k := 2) ![r₁, r₂] m =
    ∑ m₁ ∈ range (2 * r₁ + 1), ∑ m₂ ∈ range (2 * r₁ + 1),
      X ^ ((r₁ ^ 2 + m₁ ^ 2 - r₁ * m₁) + (r₂ ^ 2 + m₂ ^ 2 - r₂ * m₂)) *
      qChoose X (r₁ - r₂ + m₂) m₁ * qChoose X (2 * r₂) m₂ := by
  rhs_tac₃₁

theorem seven_iff (r₁ r₂ : ℕ) (hr : r₂ ≤ r₁) :
    Conjecture (k := 2) ![r₁, r₂] ↔
    ∑ n₁ ∈ range (r₂ + 1), ∑ n₄ ∈ range (r₁ + 1),
    ∑ n₂ ∈ range (r₂ + 1), ∑ n₅ ∈ range (r₂ + 1),
      X (R := ℕ) ^ (n₁ ^ 2 + n₂ ^ 2 + n₄ ^ 2 + n₅ ^ 2 + r₂ ^ 2 + r₁ ^ 2 +
           n₁ * n₂ - n₁ * r₂ + n₂ * n₄ + n₄ * n₅ - n₄ * r₁ - n₂ * r₁ : ℤ).toNat *
      qChoose X n₅ n₂ * qChoose X r₂ n₅ *
      qChoose X r₂ n₁ * extendedQChoose X (r₁ - n₁) (n₄ - n₁) =
    ∑ m₁ ∈ range (2 * r₁ + 1), ∑ m₂ ∈ range (2 * r₁ + 1),
      X ^ ((r₁ ^ 2 + m₁ ^ 2 - r₁ * m₁) + (r₂ ^ 2 + m₂ ^ 2 - r₂ * m₂)) *
      qChoose X (r₁ - r₂ + m₂) m₁ * qChoose X (2 * r₂) m₂ := by
  rw [Conjecture, lhs_seven, rhs_seven hr]

theorem qReparam_ten (n₁ n₄ n₇ n₂ n₅ n₈ r₁ r₂ r₃ : ℕ) :
    qReparam (k := 3) ![r₁, r₂, r₃] ![n₁, n₄, n₇, n₂, n₅, n₈] =
    n₁ ^ 2 + n₂ ^ 2 + n₄ ^ 2 + n₅ ^ 2 + n₇ ^ 2 + n₈ ^ 2 + r₃ ^ 2 + r₂ ^ 2 + r₁ ^ 2 +
    n₁ * n₂ - n₁ * r₃ + n₂ * n₄ - n₂ * r₂ + n₄ * n₅ - n₄ * r₂ +
    n₅ * n₇ - n₅ * r₁ + n₇ * n₈ - n₇ * r₁ := by
  rw [← Q_reindex_eq_qReparam, Q_three_ten]
  simp

theorem lhsReparam_ten (n₁ n₄ n₇ n₂ n₅ n₈ r₁ r₂ r₃ : ℕ) :
    lhsReparam 3 ![r₁, r₂, r₃] ![n₁, n₄, n₇, n₂, n₅, n₈] =
    X ^ (n₁ ^ 2 + n₂ ^ 2 + n₄ ^ 2 + n₅ ^ 2 + n₇ ^ 2 + n₈ ^ 2 + r₃ ^ 2 + r₂ ^ 2 + r₁ ^ 2 +
        n₁ * n₂ - n₁ * r₃ + n₂ * n₄ - n₂ * r₂ + n₄ * n₅ - n₄ * r₂ +
        n₅ * n₇ - n₅ * r₁ + n₇ * n₈ - n₇ * r₁ : ℤ).toNat *
      qChoose X n₅ n₂ * qChoose X n₈ n₅ * qChoose X r₃ n₈ * qChoose X r₃ n₁ *
      extendedQChoose X (r₂ - n₁) (n₄ - n₁) *
      extendedQChoose X (r₁ - n₄) (n₇ - n₄) := by
  rw [← qReparam_ten, lhsReparam_succ]
  simp [← mul_assoc]

theorem lhs_ten (r₁ r₂ r₃ : ℕ) :
    ∑ᶠ m, lhsTerm (k := 3) ![r₁, r₂, r₃] (finspan {3, 3 * 3 + 1}).gaps m =
    ∑ n₁ ∈ range (r₃ + 1), ∑ n₄ ∈ range (r₂ + 1), ∑ n₇ ∈ range (r₁ + 1),
    ∑ n₂ ∈ range (r₃ + 1), ∑ n₅ ∈ range (r₃ + 1), ∑ n₈ ∈ range (r₃ + 1),
      X ^ (n₁ ^ 2 + n₂ ^ 2 + n₄ ^ 2 + n₅ ^ 2 + n₇ ^ 2 + n₈ ^ 2 + r₃ ^ 2 + r₂ ^ 2 + r₁ ^ 2 +
        n₁ * n₂ - n₁ * r₃ + n₂ * n₄ - n₂ * r₂ + n₄ * n₅ - n₄ * r₂ +
        n₅ * n₇ - n₅ * r₁ + n₇ * n₈ - n₇ * r₁ : ℤ).toNat *
      qChoose X n₅ n₂ * qChoose X n₈ n₅ * qChoose X r₃ n₈ * qChoose X r₃ n₁ *
      extendedQChoose X (r₂ - n₁) (n₄ - n₁) *
      extendedQChoose X (r₁ - n₄) (n₇ - n₄) := by
  lhs_tac₃₁ lhsReparam_ten

theorem rhs_ten {r₁ r₂ r₃ : ℕ} (hr₂₁ : r₂ ≤ r₁) (hr₃₂ : r₃ ≤ r₂) :
    ∑ᶠ m, rhsTerm (k := 3) ![r₁, r₂, r₃] m =
    ∑ m₁ ∈ range (2 * r₁ + 1), ∑ m₂ ∈ range (2 * r₁ + 1), ∑ m₃ ∈ range (2 * r₁ + 1),
      X ^ ((r₁ ^ 2 + m₁ ^ 2 - r₁ * m₁) + (r₂ ^ 2 + m₂ ^ 2 - r₂ * m₂) +
        (r₃ ^ 2 + m₃ ^ 2 - r₃ * m₃)) *
      qChoose X (r₁ - r₂ + m₂) m₁ * qChoose X (r₂ - r₃ + m₃) m₂ * qChoose X (2 * r₃) m₃ := by
  rhs_tac₃₁

theorem ten_iff {r₁ r₂ r₃ : ℕ} (hr₂₁ : r₂ ≤ r₁) (hr₃₂ : r₃ ≤ r₂) :
    Conjecture (k := 3) ![r₁, r₂, r₃] ↔
    ∑ n₁ ∈ range (r₃ + 1), ∑ n₄ ∈ range (r₂ + 1), ∑ n₇ ∈ range (r₁ + 1),
    ∑ n₂ ∈ range (r₃ + 1), ∑ n₅ ∈ range (r₃ + 1), ∑ n₈ ∈ range (r₃ + 1),
      X (R := ℕ) ^ (n₁ ^ 2 + n₂ ^ 2 + n₄ ^ 2 + n₅ ^ 2 + n₇ ^ 2 + n₈ ^ 2 +
           r₃ ^ 2 + r₂ ^ 2 + r₁ ^ 2 +
           n₁ * n₂ - n₁ * r₃ + n₂ * n₄ - n₂ * r₂ + n₄ * n₅ - n₄ * r₂ +
           n₅ * n₇ - n₅ * r₁ + n₇ * n₈ - n₇ * r₁ : ℤ).toNat *
      qChoose X n₅ n₂ * qChoose X n₈ n₅ * qChoose X r₃ n₈ *
      qChoose X r₃ n₁ *
      extendedQChoose X (r₂ - n₁) (n₄ - n₁) *
      extendedQChoose X (r₁ - n₄) (n₇ - n₄) =
    ∑ m₁ ∈ range (2 * r₁ + 1), ∑ m₂ ∈ range (2 * r₁ + 1), ∑ m₃ ∈ range (2 * r₁ + 1),
      X ^ ((r₁ ^ 2 + m₁ ^ 2 - r₁ * m₁) + (r₂ ^ 2 + m₂ ^ 2 - r₂ * m₂) +
        (r₃ ^ 2 + m₃ ^ 2 - r₃ * m₃)) *
      qChoose X (r₁ - r₂ + m₂) m₁ * qChoose X (r₂ - r₃ + m₃) m₂ * qChoose X (2 * r₃) m₃ := by
  rw [Conjecture, lhs_ten, rhs_ten hr₂₁ hr₃₂]

end small_cases

end HJO.SumToSum.ThreeOne

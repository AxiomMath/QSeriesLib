module

import Mathlib.Data.NNReal.Basic
public import Mathlib.Data.NNReal.Defs
import Mathlib.Order.Interval.Set.Pi

/-! # Nonnegative real numbers
-/

@[expose] public section

open NNReal

instance : FaithfulSMul ℝ≥0 ℝ where
  eq_of_smul_eq_smul h := by simpa [← Algebra.algebraMap_eq_smul_one] using h 1

theorem Pi.Ici_zero_nnreal_eq_range_coe_comp {n : Type*} :
    (Set.Ici 0 : Set (n → ℝ)) = Set.range (toReal ∘ ·) := by
  simp_rw [← Set.pi_univ_Ici, Pi.zero_apply, ← range_coe, ← Set.range_piMap]
  rfl

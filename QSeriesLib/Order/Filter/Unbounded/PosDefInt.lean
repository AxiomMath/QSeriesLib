module

public import QSeriesLib.LinearAlgebra.PolyhedralCone
public import QSeriesLib.LinearAlgebra.QuadraticForm.Basic
import QSeriesLib.LinearAlgebra.QuadraticForm.Int
public import QSeriesLib.Order.Filter.Unbounded.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order

/-! # Unboundedness of positive definite integer quadratic forms

A positive definite quadratic form on `n → ℤ` is unbounded along the cofinite filter.
-/

@[expose] public section

open Int

namespace Filter.Unbounded

theorem of_posDef_int {n : Type*} [Finite n] {Q : QuadraticForm ℤ (n → ℤ)} (hQ : Q.PosDef) :
    Unbounded Q := by
  unfold Unbounded
  simp_rw [tendsto_atTop, eventually_cofinite, not_le]
  exact Q.finite_setOf_lt_int_of_posDef hQ

theorem toNat_of_posDef_int {n : Type*} [Finite n] {Q : QuadraticForm ℤ (n → ℤ)} (hQ : Q.PosDef) :
    Unbounded (Q · |>.toNat) := by
  have key := of_posDef_int hQ
  simp_rw [Unbounded, tendsto_atTop, le_toNat (hQ.nonneg _)] at key ⊢
  exact (key ·)

theorem of_posDefOn_int {n : Type*} [Fintype n] {Q : QuadraticForm ℤ (n → ℤ)} {S : Set (n → ℤ)}
    (hQ : Q.PosDefOn S) {ι : Type*} [Finite ι] (L : ι → n → ℤ) (hs : S = polyhedralCone L) :
    Unbounded (Q ∘ Subtype.val (p := S)) := by
  simpa [comp_subtypeVal_iff] using Q.finite_setOf_lt_int_of_posDefOn hQ _ hs

theorem toNat_of_posDefOn_int
    {n : Type*} [Fintype n] {Q : QuadraticForm ℤ (n → ℤ)} {S : Set (n → ℤ)}
    (hQ : Q.PosDefOn S) {ι : Type*} [Finite ι] (L : ι → n → ℤ) (hs : S = polyhedralCone L) :
    Unbounded fun i : S ↦ (Q i).toNat := by
  have key := of_posDefOn_int hQ _ hs
  simp_rw [Unbounded, tendsto_atTop] at key ⊢
  simp only [le_toNat, hQ.nonneg, Subtype.prop]
  exact (key ·)

end Filter.Unbounded

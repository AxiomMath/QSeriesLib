module

import QSeriesLib.Algebra.Order.Module.Defs
public import QSeriesLib.LinearAlgebra.PolyhedralCone
public import QSeriesLib.LinearAlgebra.QuadraticForm.Basis
import QSeriesLib.LinearAlgebra.QuadraticForm.IntRat
import QSeriesLib.LinearAlgebra.QuadraticForm.RatReal
import QSeriesLib.LinearAlgebra.QuadraticForm.Real
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Real.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Quadratic forms over ℤ -/

@[expose] public section

open Matrix TensorProduct Finset QuadraticMap

namespace QuadraticForm

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem _root_.QuadraticMap.PosDefOn.piBaseChange_int_real
    {Q : QuadraticForm ℤ (n → ℤ)} {S : Set (n → ℤ)} (hQ : Q.PosDefOn S)
    {ι : Type*} [Finite ι] (L : ι → n → ℤ)
    (hs : S = polyhedralCone L)
    (SR : Set (n → ℝ)) (hsr : SR = polyhedralCone (R := ℝ) (L · ·)) :
    (Q.piBaseChange ℝ).PosDefOn SR := by
  rw [← Q.piBaseChange_piBaseChange ℤ ℚ ℝ]
  refine (hQ.piBaseChange_int_rat _ ?_).piBaseChange_rat_real (L · ·) rfl _ hsr
  intro x hxs
  obtain ⟨d, hd0, y, rfl⟩ := Rat.exists_pi_int x
  refine ⟨1 / d, _, hs ▸ fun i ↦ ?_, rfl⟩
  have := hxs i
  rw [dotProduct_smul, smul_nonneg_iff_of_pos (by positivity)] at this
  simpa [← Int.cast_nonneg_iff (R := ℚ), dotProduct] using this

theorem _root_.QuadraticMap.PosDef.piBaseChange_int_real
    {Q : QuadraticForm ℤ (n → ℤ)} (hQ : Q.PosDef) : (Q.piBaseChange ℝ).PosDef :=
  Q.piBaseChange_piBaseChange ℤ ℚ ℝ ▸ hQ.piBaseChange_int_rat.piBaseChange_rat_real

theorem finite_setOf_le_int_of_posDefOn
    {n : Type*} [Fintype n] {Q : QuadraticForm ℤ (n → ℤ)} {S : Set (n → ℤ)} (hQ : Q.PosDefOn S)
    {ι : Type*} [Finite ι] (L : ι → n → ℤ) (hs : S = polyhedralCone L) (m : ℤ) :
    Set.Finite {x : n → ℤ | x ∈ S ∧ Q x ≤ m} := by
  subst S
  classical
  have := hQ.piBaseChange_int_real L rfl _ rfl
  obtain ⟨M, hm0, hm⟩ := exists_bound_real_of_posDefOn_polyhedralCone this _ rfl m
  exact .subset (.pi fun _ ↦ Set.finite_Icc (-⌊M⌋) ⌊M⌋) fun x hx i _ ↦ by
    simpa [← abs_le, ← Int.cast_abs, ← Int.le_floor] using hm (x ·)
      (fun i ↦ by simpa [← Int.cast_nonneg_iff (R := ℝ), dotProduct] using hx.1 i)
      (by simpa using hx.2) i

theorem finite_setOf_lt_int_of_posDefOn
    {n : Type*} [Fintype n] {Q : QuadraticForm ℤ (n → ℤ)} {S : Set (n → ℤ)} (hQ : Q.PosDefOn S)
    {ι : Type*} [Finite ι] (L : ι → n → ℤ) (hs : S = polyhedralCone L) (m : ℤ) :
    Set.Finite {x : n → ℤ | x ∈ S ∧ Q x < m} :=
  finite_setOf_le_int_of_posDefOn hQ L hs m |>.subset (by grind)

theorem finite_setOf_le_int_of_posDef
    {n : Type*} [Finite n] {Q : QuadraticForm ℤ (n → ℤ)} (hQ : Q.PosDef) (m : ℤ) :
    Set.Finite {x : n → ℤ | Q x ≤ m} := by
  have := Fintype.ofFinite n
  simpa using finite_setOf_le_int_of_posDefOn (hQ.posDefOn .univ) Fin.elim0 (by simp) m

theorem finite_setOf_lt_int_of_posDef
    {n : Type*} [Finite n] {Q : QuadraticForm ℤ (n → ℤ)} (hQ : Q.PosDef) (m : ℤ) :
    Set.Finite {x : n → ℤ | Q x < m} :=
  finite_setOf_le_int_of_posDef hQ m |>.subset (by grind)

end QuadraticForm

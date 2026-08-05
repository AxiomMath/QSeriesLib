module

public import Mathlib.Algebra.Algebra.Rat

/-! # `ℚ`-algebras
-/

@[expose] public section

@[simp] theorem algebraMap_rat_eq (K : Type*) [DivisionRing K] [CharZero K] :
    algebraMap ℚ K = Rat.castHom K := rfl

theorem coe_algebraMap_rat (K : Type*) [DivisionRing K] [CharZero K] :
    ⇑(algebraMap ℚ K) = (↑) := rfl

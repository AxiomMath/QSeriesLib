module

public import Mathlib.Algebra.Algebra.Basic

/-! # Basic algebra lemmas
-/

@[expose] public section

@[simp] theorem algebraMap_nat_eq (R : Type*) [Semiring R] :
    algebraMap ℕ R = Nat.castRingHom R := rfl

theorem coe_algebraMap_nat (R : Type*) [Semiring R] : ⇑(algebraMap ℕ R) = (↑) := rfl

theorem coe_algebraMap_int {R : Type*} [Ring R] : ⇑(algebraMap ℤ R) = (↑) := rfl

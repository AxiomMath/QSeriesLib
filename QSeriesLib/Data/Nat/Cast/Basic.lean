module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Nat.Cast.Basic

/-! # Cast lemmas for `ℕ`
-/

@[expose] public section

@[simp] theorem coe_eq_natCast {R : Type*} [NonAssocSemiring R] (f : ℕ →+* R) : ⇑f = (↑) := by
  rw [RingHom.eq_natCast' f]
  rfl

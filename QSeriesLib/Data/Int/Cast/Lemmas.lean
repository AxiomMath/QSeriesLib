module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Lemmas

/-! # Cast lemmas for `ℤ`
-/

@[expose] public section

@[simp] theorem coe_eq_intCast {R : Type*} [NonAssocRing R] (f : ℤ →+* R) : ⇑f = (↑) := by
  rw [RingHom.eq_intCast' f]
  rfl

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Cast.Defs

/-! # Cast lemmas for `ℚ`
-/

@[expose] public section

@[simp] theorem coe_eq_ratCast
    {K : Type*} [DivisionRing K] (f : ℚ →+* K) : ⇑f = (↑) :=
  funext <| eq_ratCast f

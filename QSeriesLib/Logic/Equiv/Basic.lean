module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Set.Defs

/-! # Basic `Equiv` lemmas
-/

@[expose] public section

@[simp]
theorem Equiv.piCongrLeft_preimage_Ici_zero {α β : Type*} (P : β → Type*)
    [∀ i, Zero (P i)] [∀ i, Preorder (P i)] (e : α ≃ β) :
    Equiv.piCongrLeft P e ⁻¹' .Ici 0 = .Ici 0 := by
  ext; simp [Pi.le_def, e.surjective.forall]

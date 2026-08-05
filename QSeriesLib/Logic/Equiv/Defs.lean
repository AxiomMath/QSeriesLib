module

public import Mathlib.Logic.Equiv.Defs

/-! # `Equiv` definitions
-/

@[expose] public section

namespace Equiv

@[simp] theorem arrowCongr_apply' {α₁ β₁ α₂ β₂ : Sort*}
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) (f : α₁ → β₁) : e₁.arrowCongr e₂ f = e₂ ∘ f ∘ e₁.symm :=
  rfl

end Equiv

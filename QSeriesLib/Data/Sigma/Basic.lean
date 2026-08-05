module

public import Mathlib.Data.Sigma.Basic

/-! # Basic `Sigma` lemmas
-/

@[expose] public section

@[simp] theorem Sigma.curry_apply {α : Type*} {β : α → Type*} {γ : (a : α) → β a → Type*}
    (f : (x : Sigma β) → γ x.fst x.snd) (x : α) (y : β x) :
    Sigma.curry f x y = f ⟨x, y⟩ := rfl

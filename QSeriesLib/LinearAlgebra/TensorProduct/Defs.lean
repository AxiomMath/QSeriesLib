module

public import Mathlib.LinearAlgebra.TensorProduct.Defs

/-! # Tensor product definitions
-/

@[expose] public section

namespace TensorProduct
variable {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂]

theorem quotientMk_eq_sum (x : List (M₁ × M₂)) :
    Eq (α := M₁ ⊗[R] M₂) ⟦.ofList x⟧ (x.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum := by
  induction x with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

open Multiset in
theorem quotientMk_eq_multisetSum (x : List (M₁ × M₂)) :
    Eq (α := M₁ ⊗[R] M₂) ⟦.ofList x⟧ ((x : Multiset (M₁ × M₂)).map fun p ↦ p.1 ⊗ₜ[R] p.2).sum := by
  rw [quotientMk_eq_sum, ← sum_coe, ← map_coe]

end TensorProduct

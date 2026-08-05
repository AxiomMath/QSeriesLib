module

import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs

/-! # Basic group lemmas
-/

@[expose] public section

/-- Yes you read that right -/
theorem AddCommGroup.toAddMonoid_injective (α : Type*)
    (i₁ i₂ : AddCommGroup α) (ih : i₁.toAddMonoid = i₂.toAddMonoid) : i₁ = i₂ := by
  have h1 := @add_neg_cancel _ i₂.toAddGroup
  have h2 := @sub_eq_add_neg _ i₂.toSubNegMonoid
  have h3 := @natCast_zsmul _ i₂.toSubNegMonoid
  have h4 := @neg_zsmul _ i₂.toSubtractionMonoid
  obtain @⟨@⟨@⟨a, ⟨n⟩, ⟨s⟩, ⟨z⟩, _⟩⟩⟩ := i₂
  obtain rfl : i₁.toAddMonoid = a := ih
  obtain rfl : (-·) = n := funext fun x ↦ neg_unique (add_neg_cancel x) (h1 x)
  obtain rfl : (· - ·) = s := funext₂ fun x y ↦ sub_eq_add_neg x y ▸ (h2 x y).symm
  obtain rfl : (· • ·) = z := funext₂ fun n x ↦ by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp [show z n x = n • x from h3 x n]
    · simp [show z (-n) x = -z n x from h4 x n, show z n x = n • x from h3 x n]
  rfl

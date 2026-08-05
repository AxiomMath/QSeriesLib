module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-! # Basic `Int` lemmas
-/

@[expose] public section

@[simp] theorem Int.forall_zero_le {P : ℤ → Prop} :
    (∀ n, 0 ≤ n → P n) ↔ ∀ n : ℕ, P n :=
  ⟨fun h n ↦ h n (Int.natCast_nonneg n), fun h _n hn ↦ Int.natCast_toNat_eq_self.mpr hn ▸ h _⟩

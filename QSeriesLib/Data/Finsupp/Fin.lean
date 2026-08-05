module

public import Mathlib.Data.Finsupp.Fin

/-! # `Finsupp` indexed by `Fin n`
-/

@[expose] public section

namespace Finsupp

/-- The equivalence `α × (Fin n →₀ α) ≃ (Fin (n+1) →₀ α)` pairing an element with a finsupp
on `Fin n`, via `Finsupp.cons`. -/
@[simps!] noncomputable def consEquiv (n : ℕ) (α : Type*) [Zero α] :
    α × (Fin n →₀ α) ≃ (Fin (n + 1) →₀ α) where
  toFun p := p.2.cons p.1
  invFun v := ⟨v 0, v.tail⟩
  right_inv v := by simp

end Finsupp

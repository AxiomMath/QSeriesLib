module

public import Mathlib.Data.Matrix.Mul

/-! # Matrices
-/

@[expose] public section

open Matrix

theorem Matrix.comp_mulVec
    {R S m n : Type*} [CommSemiring R] [CommSemiring S] [Fintype n]
    (M : Matrix m n R) (v : n → R)
    {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) := by
  ext i
  simp [mulVec_eq_sum, mul_comm]

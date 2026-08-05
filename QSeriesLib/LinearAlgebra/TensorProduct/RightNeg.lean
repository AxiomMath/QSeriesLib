module

import QSeriesLib.Algebra.Group.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Negation on the right of tensor product

The instances conflict with the usual ones so are scoped to `TensorProduct.RightNeg`.
-/

@[expose] public section

namespace TensorProduct.RightNeg
variable (R M N : Type*) [CommSemiring R] [AddCommMonoid M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- Negation on `M ⊗[R] N` acting on the right factor only. -/
def rightNeg : M ⊗[R] N →ₗ[R] M ⊗[R] N :=
  lift <| (mk R M N).compl₁₂ .id (- .id)

/-- `Neg` instance on `M ⊗[R] N` induced by negation on the right factor. -/
scoped instance neg' : Neg (M ⊗[R] N) := ⟨rightNeg R M N⟩

/-- Integer scalar multiplication on `M ⊗[R] N` acting on the right factor only. -/
def rightIntSMul (n : ℤ) : M ⊗[R] N →ₗ[R] M ⊗[R] N :=
  lift <| (mk R M N).compl₁₂ .id (n • .id)

@[simp] theorem rightIntSMul_add (m n : ℤ) :
    rightIntSMul R M N (m + n) = rightIntSMul R M N m + rightIntSMul R M N n := by
  refine ext ?_
  ext
  simp [rightIntSMul, tmul_add]

@[simp] theorem rightIntSMul_one : rightIntSMul R M N 1 = .id := by
  refine ext ?_
  ext
  simp [rightIntSMul]

theorem rightIntSMul_neg_one : rightIntSMul R M N (-1) = rightNeg R M N := by
  refine ext ?_
  ext
  simp [rightIntSMul, rightNeg]

@[simp] theorem rightIntSMul_zero : rightIntSMul R M N 0 = 0 := by
  refine ext ?_
  ext
  simp [rightIntSMul]

@[simp] theorem rightIntSMul_neg (n : ℤ) : rightIntSMul R M N (-n) =
    rightNeg R M N ∘ₗ rightIntSMul R M N n := by
  refine ext ?_
  ext
  simp [rightIntSMul, rightNeg]

/-- `AddCommGroup` instance on `M ⊗[R] N` using the group structure of the right factor. -/
scoped instance addCommGroup' : AddCommGroup (M ⊗[R] N) where
  zsmul := (rightIntSMul R M N ·)
  neg_add_cancel x := by
    change rightNeg R M N x + LinearMap.id (R := R) x = 0
    rw [← rightIntSMul_neg_one, ← rightIntSMul_one, ← LinearMap.add_apply, ← rightIntSMul_add,
      neg_add_cancel, rightIntSMul_zero, LinearMap.zero_apply]
  zsmul_zero' x := show rightIntSMul _ _ _ _ _ = 0 by simp
  zsmul_succ' _ _ := show rightIntSMul _ _ _ _ _ = rightIntSMul _ _ _ _ _ + _ by simp
  zsmul_neg' n x := show rightIntSMul _ _ _ _ _ = -rightIntSMul _ _ _ _ _ by
    simp [Int.negSucc_eq, -neg_add_rev, -rightIntSMul_add]; rfl

end RightNeg

section lemmas
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommGroup N]
  [Module R M] [Module R N]

open scoped RightNeg in
/-- Scoped to `RightNeg`. -/
theorem neg_tmul' (x : M) (y : N) : -(x ⊗ₜ[R] y) = x ⊗ₜ[R] (-y) := rfl

open scoped RightNeg in
/-- Scoped to `RightNeg`. -/
theorem tmul_sub' (a : M) (b c : N) :
    a ⊗ₜ[R] (b - c) = a ⊗ₜ[R] b - a ⊗ₜ[R] c := by
  simp [sub_eq_add_neg, tmul_add, neg_tmul']

end lemmas

section comparison
variable {R M N : Type*} [CommSemiring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

theorem addCommGroup'_eq_addCommGroup : RightNeg.addCommGroup' R M N = addCommGroup :=
  AddCommGroup.toAddMonoid_injective _ _ _ rfl

theorem rightNegNeg_eq_neg : RightNeg.neg' R M N = neg :=
  congr(($addCommGroup'_eq_addCommGroup).toNeg)

end comparison

end TensorProduct

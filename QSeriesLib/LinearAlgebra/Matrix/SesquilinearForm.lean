module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-! # Matrices of sesquilinear forms
-/

@[expose] public section

open Matrix Finset

namespace LinearMap

@[simp] theorem vecMul_toMatrix₂'_dotProduct {R : Type*} [CommSemiring R]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B : (m → R) →ₗ[R] (n → R) →ₗ[R] R) (x : m → R) (y : n → R) :
    x ᵥ* (B.toMatrix₂' R) ⬝ᵥ y = B x y := by
  simp_rw [dotProduct, vecMul_eq_sum]
  conv_rhs => rw [pi_eq_sum_univ' x, pi_eq_sum_univ' y]
  simp [LinearMap.toMatrix₂'_apply, sum_mul, mul_sum]
  simp [← mul_assoc, mul_comm]

@[simp] theorem toMatrix₂'_flip {R : Type*} [CommSemiring R]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B : (m → R) →ₗ[R] (n → R) →ₗ[R] R) :
    B.flip.toMatrix₂' R = (B.toMatrix₂' R)ᵀ := by
  ext i j
  simp

theorem IsSymm.flip_eq_self
    {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M}
    (hB : B.IsSymm) : LinearMap.flip B = B :=
  .symm <| LinearMap.isSymm_iff_eq_flip.mp hB

end LinearMap

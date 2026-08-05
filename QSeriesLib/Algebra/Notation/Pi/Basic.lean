module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Notation.Pi.Basic

/-! # Notation for `Π i, α i`
-/

@[expose] public section

namespace Pi

@[simp] theorem comp_single {ι M N : Type*} [Zero M] [Zero N] [DecidableEq ι]
    {F : Type*} [FunLike F M N] [ZeroHomClass F M N] (f : F) (i : ι) (x : M) :
    f ∘ Pi.single i x = Pi.single i (f x) := by grind

variable {ι : Type*} {M N F : ι → Type*}

@[to_additive (attr := simp)] theorem map_one [∀ i, One (M i)] [∀ i, One (N i)]
    [∀ i, FunLike (F i) (M i) (N i)] [∀ i, OneHomClass (F i) (M i) (N i)]
    (f : ∀ i, F i) : Pi.map (f ·) 1 = 1 := by ext; simp

@[to_additive (attr := simp)] theorem map_mul [∀ i, Mul (M i)] [∀ i, Mul (N i)]
    [∀ i, FunLike (F i) (M i) (N i)] [∀ i, MulHomClass (F i) (M i) (N i)]
    (f : ∀ i, F i) (x y : (i : ι) → M i) :
    Pi.map (f ·) (x * y) = Pi.map (f ·) x * Pi.map (f ·) y := by ext; simp

@[to_additive (attr := simp)] theorem map_inv [∀ i, Group (M i)] [∀ i, DivisionMonoid (N i)]
    [∀ i, FunLike (F i) (M i) (N i)] [∀ i, MonoidHomClass (F i) (M i) (N i)]
    (f : ∀ i, F i) (x : (i : ι) → M i) :
    Pi.map (f ·) x⁻¹ = (Pi.map (f ·) x)⁻¹ := by ext; simp

@[to_additive (attr := simp)] theorem map_div [∀ i, Group (M i)] [∀ i, DivisionMonoid (N i)]
    [∀ i, FunLike (F i) (M i) (N i)] [∀ i, MonoidHomClass (F i) (M i) (N i)]
    (f : ∀ i, F i) (x y : (i : ι) → M i) :
    Pi.map (f ·) (x / y) = Pi.map (f ·) x / Pi.map (f ·) y := by ext; simp

@[to_additive (attr := simp)] theorem map_pow [∀ i, Monoid (M i)] [∀ i, Monoid (N i)]
    [∀ i, FunLike (F i) (M i) (N i)] [∀ i, MonoidHomClass (F i) (M i) (N i)]
    (f : ∀ i, F i) (x : (i : ι) → M i) (n : ℕ) :
    Pi.map (f ·) (x ^ n) = Pi.map (f ·) x ^ n := by ext; simp

end Pi

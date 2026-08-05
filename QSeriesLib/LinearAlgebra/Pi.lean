module

public import Mathlib.LinearAlgebra.Pi

/-! # Linear algebra on `Π i, M i`
-/

@[expose] public section

namespace LinearMap

@[simp] theorem piMap_single {R ι : Type*} [Semiring R] {φ : ι → Type*} [∀ i, AddCommMonoid (φ i)]
    [∀ i, Module R (φ i)] {ψ : ι → Type*} [∀ i, AddCommMonoid (ψ i)] [∀ i, Module R (ψ i)]
    [DecidableEq ι] (f : ∀ i, φ i →ₗ[R] ψ i) (i : ι) (x : φ i) :
    piMap f (Pi.single i x) = Pi.single i (f i x) := by
  ext j
  obtain rfl | h := eq_or_ne i j
  · simp [piMap]
  · simp [piMap, h]

end LinearMap

@[simp]
theorem LinearEquiv.coe_piCongrLeft {R ι ι' : Type*} [Semiring R] (φ : ι → Type*)
    [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] (e : ι' ≃ ι) :
    ⇑(LinearEquiv.piCongrLeft R φ e) = Equiv.piCongrLeft φ e := rfl

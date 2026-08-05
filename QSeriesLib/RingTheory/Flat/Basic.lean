module

public import Mathlib.RingTheory.Flat.Basic

/-! # Flat modules
-/

@[expose] public section

open TensorProduct

theorem Submodule.toBaseChange_bijective_of_flat
    {R M : Type*} (A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Module.Flat R A]
    [AddCommMonoid M] [Module R M] (p : Submodule R M) :
    Function.Bijective (p.toBaseChange A) :=
  ⟨(LinearMap.injective_rangeRestrict_iff ..).mpr <|
    Module.Flat.lTensor_preserves_injective_linearMap _ <| Submodule.subtype_injective _,
    p.toBaseChange_surjective A⟩

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Topology on quadratic forms
-/

@[expose] public section

@[fun_prop] theorem QuadraticMap.continuous {R M N : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [AddCommGroup M] [TopologicalSpace M]
    [Module R M] [Module.Finite R M] [IsModuleTopology R M]
    [AddCommGroup N] [TopologicalSpace N] [Module R N] [IsModuleTopology R N]
    (Q : QuadraticMap R M N) :
    Continuous Q :=
  let ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have hfo := IsModuleTopology.isOpenQuotientMap_of_surjective hf
  let ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (Q.comp f)
  (IsOpenQuotientMap.continuous_comp_iff hfo).mp <|
  show Continuous (Q.comp f) from
  hB ▸ show Continuous fun p ↦ B p p by fun_prop

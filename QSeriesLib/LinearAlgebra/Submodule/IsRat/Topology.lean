module

public import QSeriesLib.LinearAlgebra.Submodule.IsRat.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Topology.Algebra.Field

/-! # Topology of rational submodules
-/

@[expose] public section

theorem Submodule.span_subset_closure_pi {F K n : Type*}
    [Field F] [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [Algebra F K]
    (h_dense : DenseRange (algebraMap F K))
    (p : Submodule F (n → F)) : ↑(span K ((algebraMap F K ∘ ·) '' SetLike.coe p)) ⊆
      closure ((algebraMap F K ∘ ·) '' SetLike.coe p) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem s hs => exact subset_closure hs
  | zero => exact subset_closure ⟨0, p.zero_mem, by simp⟩
  | add x y _ _ ihx ihy =>
    refine map_mem_closure₂ continuous_add ihx ihy ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact ⟨u + v, p.add_mem hu hv, by ext; simp [Function.comp, map_add]⟩
  | smul k x _ ih =>
    refine map_mem_closure₂ continuous_smul (h_dense k) ih ?_
    rintro _ ⟨f, rfl⟩ _ ⟨v, hv, rfl⟩
    exact ⟨f • v, p.smul_mem f hv, by ext; simp [Function.comp]⟩

theorem Set.IsRat.subset_closure_inter_range {F K n : Type*} [Fintype n]
    [Field F] [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [Algebra F K]
    (h_dense : DenseRange (algebraMap F K))
    {p : Set (n → K)} (hp : p.IsRat F) :
    p ⊆ closure (p ∩ Set.range (algebraMap F K ∘ ·)) := by
  obtain ⟨p, rfl⟩ := hp.exists_submodule
  rw [← Set.image_preimage_eq_inter_range]
  nth_rw 1 [hp.eq_span_image_preimage]
  exact Submodule.span_subset_closure_pi h_dense ((p.restrictScalars F).comap
    (LinearMap.piMap fun _ ↦ Algebra.linearMap F K))

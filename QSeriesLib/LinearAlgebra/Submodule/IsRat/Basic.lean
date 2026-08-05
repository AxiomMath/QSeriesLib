module

import QSeriesLib.Algebra.Notation.Pi.Basic
import QSeriesLib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Rationally defined subsets -/

universe u

@[expose] public section

open Matrix Submodule

/-- A **rationally defined subset** is one that is defined by rational equations over the smaller
ring. -/
@[mk_iff]
structure Set.IsRat (R : Type u) {S : Type*} {n : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra R S] [Fintype n]
    (U : Set (n → S)) : Prop where
  exists_matrix : ∃ m : Type u, ∃ M : Matrix m n R,
    LinearMap.ker (M.map (algebraMap R S)).mulVecLin = U

namespace Set.IsRat
variable {R S n : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Fintype n]

theorem exists_submodule {U : Set (n → S)} (hU : U.IsRat R) :
    ∃ p : Submodule S (n → S), p = U := by
  obtain ⟨m, M, hM⟩ := hU
  simp [← hM]

theorem of_matrix {U : Set (n → S)} {m : Type*} (M : Matrix m n R)
    (hM : LinearMap.ker (M.map (algebraMap R S)).mulVecLin = U) : U.IsRat R := by
  obtain ⟨n', ⟨e⟩⟩ := Finite.exists_equiv_fin n
  refine ⟨{row : Fin n' → R // ∃ i : m, M i = row ∘ e}, .of fun i j ↦ i.1 (e j), hM ▸ ?_⟩
  ext x
  simp only [LinearMap.mem_ker, mulVecBilin_apply, mulVec_eq_sum, op_smul_eq_smul, funext_iff,
    Finset.sum_apply, Pi.smul_apply, transpose_apply, map_apply, of_apply, smul_eq_mul,
    Pi.zero_apply, Subtype.forall, Function.comp_apply, forall_exists_index, SetLike.mem_coe]
  refine ⟨fun h i ↦ ?_, fun h row i hi ↦ ?_⟩
  · simpa using h (M i ∘ e.symm) i (by simp)
  · simpa [← hi] using h i

theorem univ : (Set.univ : Set (n → S)).IsRat R := .of_matrix (m := Empty) 0 (by simp)

theorem singleton_zero : ({0} : Set (n → S)).IsRat R :=
  open Classical in .of_matrix (m := n) 1 (by simp)

theorem dotProduct (v : n → R) :
    {x | (algebraMap R S ∘ v) ⬝ᵥ x = 0}.IsRat R :=
  .of_matrix (m := Unit) (.of fun _ ↦ v) <| by
    ext; simp [funext_iff, mul_comm, mulVec_eq_sum, _root_.dotProduct]

theorem iInter {ι : Sort*} {U : ι → Set (n → S)} (hU : ∀ i, (U i).IsRat R) :
    (iInter U).IsRat R := by
  rw [← iInter_plift_down]
  simp_rw [isRat_iff] at hU
  choose m M hM using hU
  refine .of_matrix (m := (i : PLift ι) × m i.down) (.of fun i j ↦ M i.1.down i.2 j) ?_
  ext; simp [← hM, funext_iff, Sigma.forall, mulVec_eq_sum]

theorem iInter₂ {ι : Sort*} {κ : ι → Sort*} {U : (i : ι) → κ i → Set (n → S)}
    (hU : ∀ i k, (U i k).IsRat R) :
    (Set.iInter (fun i ↦ .iInter (U i))).IsRat R :=
  .iInter fun _ ↦ .iInter <| hU _

theorem forall₂ {ι : Sort*} {κ : ι → Sort*} {U : (i : ι) → κ i → (n → S) → Prop}
    (hU : ∀ i k, {x | U i k x}.IsRat R) :
    {x | ∀ i k, U i k x}.IsRat R := by
  simpa [ofPred_forall] using iInter₂ hU

theorem sInter (UU : Set (Set (n → S))) (hU : ∀ U ∈ UU, U.IsRat R) : (sInter UU).IsRat R :=
  sInter_eq_iInter (s := UU) ▸ .iInter fun U ↦ hU _ U.2

theorem inter {U₁ U₂ : Set (n → S)} (hU₁ : U₁.IsRat R) (hU₂ : U₂.IsRat R) :
    (U₁ ∩ U₂).IsRat R :=
  inter_eq_iInter (s₁ := U₁) (s₂ := U₂) ▸ .iInter (by grind)

theorem eq_span_image_preimage {F K : Type*} [Field F] [Field K] [Algebra F K]
    {U : Set (n → K)} (hU : U.IsRat F) :
    U = span K ((algebraMap F K ∘ ·) '' ((algebraMap F K ∘ ·) ⁻¹' U)) := by
  obtain ⟨m, M, rfl⟩ := hU
  nth_rw 1 [ker_mulVecLin_map_eq_span_image_ker_mulVecLin]
  congr 2
  ext
  simp [funext_iff, mulVec_eq_sum, ← (algebraMap F K).injective.eq_iff, Algebra.smul_def]

theorem of_matrix_set {m : Type*}
    (M : Matrix m n R) (s : Set m) :
    {x | ∀ i ∈ s, (M.map (algebraMap R S) *ᵥ x) i = 0}.IsRat R := by
  simp_rw [ofPred_forall]
  exact .iInter fun i ↦ .iInter fun hi ↦ dotProduct (M i)

theorem of_apply (i : n) : {x : n → S | x i = 0}.IsRat R := by
  classical
  convert dotProduct (Pi.single i (1 : R))
  simp

theorem of_apply_set (s : Set n) : {x : n → S | ∀ i ∈ s, x i = 0}.IsRat R := by
  simp_rw [ofPred_forall]
  exact .iInter fun i ↦ .iInter fun _ ↦ of_apply i

end Set.IsRat

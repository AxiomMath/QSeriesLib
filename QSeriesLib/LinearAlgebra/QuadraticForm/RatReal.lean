module

import QSeriesLib.Algebra.Algebra.Rat
import QSeriesLib.Data.Matrix.Basic
public import QSeriesLib.LinearAlgebra.PolyhedralCone
public import QSeriesLib.LinearAlgebra.QuadraticForm.Basis
import QSeriesLib.LinearAlgebra.QuadraticForm.Topology
import QSeriesLib.LinearAlgebra.Submodule.IsRat.Topology
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Positive definitness of quadratic forms on polyhedral cones: transferring from ℚ to ℝ

We prove that if a quadratic form `Q` is positive definite on a polyhedral cone `C` (a finite
intersection of halfspaces), where both `Q` and `C` are defined over `ℚ`, then the same is true
after base changing to `ℝ`.

-/

@[expose] public section

open Finset Matrix QuadraticForm PolyhedralCone

theorem of_quadratic_nonneg {a b p : ℝ} (hp : 0 < p)
    (h : ∀ ε, |ε| < p → 0 ≤ a * ε ^ 2 + b * ε) :
    0 ≤ a ∧ b = 0 := by
  have := IsLocalMin.deriv_eq_zero (f := fun ε ↦ a * ε ^ 2 + b * ε) (a := 0)
    (eventually_nhds_iff.mpr ⟨Set.Ioo (-p) p, by simpa [abs_lt] using h, isOpen_Ioo,
    neg_neg_of_pos hp, hp⟩)
  rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_const_mul_field,
    deriv_fun_pow (by fun_prop), deriv_const_mul_field, deriv_id''] at this
  obtain rfl : b = 0 := by simpa
  replace h := h (p / 2) (by simp [abs_eq_self.mpr (half_pos hp).le, hp])
  rw [zero_mul, add_zero] at h
  exact ⟨nonneg_of_mul_nonneg_left h (by positivity), rfl⟩

theorem closure_image_polyhedralCone_rat_real
    {n ι : Type*} [Fintype n] [Finite ι] (L : ι → n → ℚ) :
    closure ((Rat.cast ∘ ·) '' polyhedralCone L) =
      polyhedralCone (R := ℝ) (L · ·) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal (fun y ⟨q, hq, hqy⟩ i ↦ ?_) (isClosed_polyhedralCone _)
    subst hqy
    have := Rat.cast_nonneg (K := ℝ) |>.mpr (hq i)
    simpa [dotProduct] using this
  · have := Fintype.ofFinite ι
    intro x hx
    let L' : ι → n → ℝ := (L · ·)
    obtain ⟨hxW, hxN⟩ := mem_nullSpace_inter_posSpace L' x hx
    have rat_W : (nullSpace L' (nullSet L' x)).IsRat ℚ := isRat_nullSpace _ _
    have hx_cl := rat_W.subset_closure_inter_range (by exact Rat.denseRange_cast) hxW
    rw [mem_closure_iff] at hx_cl ⊢
    intro U hU hxU
    obtain ⟨y, ⟨hyU, hyN⟩, hyW, q, rfl⟩ := hx_cl (U ∩ posSpace L' (nullSet L' x)ᶜ)
      (.inter hU (isOpen_posSpace ..)) ⟨hxU, hxN⟩
    exact ⟨Rat.cast ∘ q, hyU, q, fun i ↦ by
      rw [← Rat.cast_nonneg (K := ℝ)]
      if hi : i ∈ nullSet L' x then simpa [dotProduct] using (hyW i hi).ge
      else simpa [dotProduct] using (hyN i hi).le, rfl⟩

namespace QuadraticMap

theorem PosDefOn.piBaseChange_rat_real
    {n ι : Type*} [Fintype n] [DecidableEq n] [Finite ι]
    {Q : QuadraticForm ℚ (n → ℚ)} {S : Set (n → ℚ)} (hQ : Q.PosDefOn S)
    (L : ι → n → ℚ) (hs : S = polyhedralCone L)
    (SR : Set (n → ℝ)) (hsr : SR = polyhedralCone (R := ℝ) (L · ·)) :
    (Q.piBaseChange ℝ).PosDefOn SR := by
  subst hs hsr
  let L' : ι → n → ℝ := (L · ·)
  change (Q.piBaseChange ℝ).PosDefOn (polyhedralCone L')
  have nonneg : ∀ x ∈ polyhedralCone L', 0 ≤ Q.piBaseChange ℝ x := by
    change polyhedralCone L' ⊆ {x | 0 ≤ Q.piBaseChange ℝ x}
    rw [← closure_image_polyhedralCone_rat_real]
    exact (IsClosed.closure_subset_iff (isClosed_le (by fun_prop) (by fun_prop))).mpr <|
      Set.image_subset_iff.mpr <| fun x hx ↦ by simpa using hQ.nonneg hx
  classical
  have := Fintype.ofFinite ι
  rintro x hxs hx0
  obtain ⟨M, hm, rfl⟩ := Q.exists_isSymm_toQuadraticForm_eq
  refine (nonneg _ hxs).lt_of_ne' fun hqx0 ↦ ?_
  let U₁ := nullSpace L' (nullSet L' x)
  have hxU₁ : x ∈ U₁ := (mem_nullSpace_inter_posSpace L' x hxs).1
  have hxN := (mem_nullSpace_inter_posSpace L' x hxs).2
  have rat_U₁ : U₁.IsRat ℚ := isRat_nullSpace _ _
  obtain ⟨US₁, hUS₁⟩ := rat_U₁.exists_submodule
  let U₂ := {y : n → ℝ | ∀ v : n → ℚ, (v · : n → ℝ) ∈ U₁ → y ᵥ* M.map (↑) ⬝ᵥ (v ·) = 0}
  have rat_U₂ : U₂.IsRat ℚ := .forall₂ fun v _ ↦ by
    convert Set.IsRat.dotProduct (S := ℝ) (M *ᵥ v) using 4
    rw [← dotProduct_mulVec, dotProduct_comm, comp_mulVec]
    simp [Function.comp_def]
  let N := posSpace L' (nullSet L' x)ᶜ
  have open_N : IsOpen N := isOpen_posSpace ..
  have hN : ∀ y ∈ U₁ ∩ N, y ∈ polyhedralCone L' := nullSpace_inter_posSpace_subset ..
  have hxU : x ∈ U₁ ∩ U₂ := by
    refine ⟨hxU₁, fun v hv ↦ ?_⟩
    let fv := fun ε : ℝ ↦ x + ε • (v · : n → ℝ)
    have : fv ⁻¹' N ∈ nhds 0 :=
      (Continuous.isOpen_preimage (by fun_prop) _ open_N).mem_nhds (by simpa [fv])
    obtain ⟨ε, hε0, hε⟩ := (nhds_basis_zero_abs_lt _).mem_iff.mp this
    refine two_nsmul_eq_zero.mp ?_
    refine (of_quadratic_nonneg (a := M.toQuadraticForm v) hε0 fun b hb ↦ ?_).2
    have := hN _ ⟨hUS₁ ▸ add_mem (hUS₁ ▸ hxU₁ :) (Submodule.smul_mem _ _ (hUS₁ ▸ hv :)),
      hε hb⟩
    convert nonneg _ this
    simp [fv, QuadraticMap.map_add, QuadraticMap.map_smul, hqx0]
    simp [piBaseChange_toQuadraticForm, polar_toQuadraticForm_of_isSymm _ (hm.map _)]
    ring
  have := (rat_U₁.inter rat_U₂).subset_closure_inter_range (by exact Rat.denseRange_cast) hxU
  replace this := mem_closure_iff.mp this (N \ {0}) (.sdiff open_N isClosed_singleton) ⟨hxN, hx0⟩
  obtain ⟨-, ⟨hyn, hy0⟩, ⟨hyu₁, hyu₂⟩, y, rfl⟩ := this
  replace hy0 : y ≠ 0 := by rintro rfl; simp at hy0
  refine hy0 <| hQ.anisotropic (fun i ↦ ?_) ?_
  · rw [← Rat.cast_nonneg (K := ℝ)]
    if hi : i ∈ nullSet L' x then simpa [dotProduct] using (hyu₁ i hi).ge
    else simpa [dotProduct] using (hyn i hi).le
  · rw [← Rat.cast_eq_zero (α := ℝ), ← piBaseChange_rat_coe (F := ℝ),
      piBaseChange_toQuadraticForm, toQuadraticForm_eq_vecMul_dotProduct]
    exact hyu₂ _ hyu₁

theorem PosDef.piBaseChange_rat_real
    {n : Type*} [Fintype n] [DecidableEq n]
    {Q : QuadraticForm ℚ (n → ℚ)} (hQ : Q.PosDef) :
    (Q.piBaseChange ℝ).PosDef := by
  rw [← posDefOn_univ] at hQ ⊢
  convert hQ.piBaseChange_rat_real Fin.elim0 (by simp) using 1
  simp

end QuadraticMap

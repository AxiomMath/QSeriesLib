module

import QSeriesLib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Finite-dimensional lemmas
-/

@[expose] public section

section ker_mulVecLin_map

open Matrix Submodule TensorProduct

theorem Matrix.rank_eq_finrank_span_row' {m n R : Type*} [Fintype n] [Field R] (A : Matrix m n R) :
    A.rank = Module.finrank R (span R (Set.range A.row)) := by
  classical
  have h1 := A.mulVecLin.finrank_range_add_finrank_ker
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (span R (Set.range A.row))
  have key : ∀ (v : n → R) (i : m),
      (Module.piEquiv n R R v) (A.row i) = (A.mulVecLin v) i := by
    intro v i; simp [Module.piEquiv_apply_apply, mulVecLin, mulVecBilin, mulVec, dotProduct, row]
  unfold Matrix.rank at h1 ⊢
  suffices h3 : (LinearMap.ker A.mulVecLin).map (Module.piEquiv n R R).toLinearMap =
      (span R (Set.range A.row)).dualAnnihilator by
    have h4 : Module.finrank R (LinearMap.ker A.mulVecLin) =
        Module.finrank R (span R (Set.range A.row)).dualAnnihilator :=
      h3 ▸ ((Module.piEquiv n R R).submoduleMap (LinearMap.ker A.mulVecLin)).finrank_eq
    omega
  ext φ
  simp only [mem_map_equiv, LinearMap.mem_ker, mulVecBilin_apply, mem_dualAnnihilator]
  have key' (i : m) : (A *ᵥ (Module.piEquiv n R R).symm φ) i = φ (A.row i) := by
    simpa using (key ((Module.piEquiv n R R).symm φ) i).symm
  constructor
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i, rfl⟩ := hw; rw [← key']; simp [h]
    | zero => simp
    | add _ _ _ _ hx hy => simp [map_add, hx, hy]
    | smul _ _ _ hx => simp [hx]
  · intro h
    ext i
    rw [key', h _ (Submodule.subset_span ⟨i, rfl⟩), Pi.zero_apply]

theorem Matrix.finrank_range_mulVecLin_eq_rank
    {m n R : Type*} [Fintype n] [Field R] (A : Matrix m n R) :
    Module.finrank R A.mulVecLin.range = A.rank := by
  rw [range_mulVecLin, ← rank_eq_finrank_span_cols]

theorem finrank_span_image_algebraMap {n : Type*} [Finite n]
    {F K : Type*} [Field F] [Field K] [Algebra F K] (p : Submodule F (n → F)) :
    Module.finrank K (span K ((algebraMap F K ∘ ·) '' SetLike.coe p)) = Module.finrank F p := by
  classical
  have := Fintype.ofFinite n
  rw [← Module.finrank_baseChange (R := K) (S := F),
    LinearEquiv.finrank_eq (.ofBijective _ <| toBaseChange_bijective_of_flat _ _),
    ← (TensorProduct.piScalarRight F K K n).finrank_map_eq,
    baseChange_eq_span, map_span, Submodule.map_coe, ← Set.image_comp]
  refine LinearEquiv.finrank_eq <| LinearEquiv.ofEq _ _ ?_
  congr 3
  ext i j
  simp [← Algebra.algebraMap_eq_smul_one]

theorem Matrix.rank_map {m n : Type*} [Fintype n] {F K : Type*} [Field F] [Field K] [Algebra F K]
    (M : Matrix m n F) : (M.map (algebraMap F K)).rank = M.rank := by
  classical
  simp_rw [rank_eq_finrank_span_row']
  rw [← finrank_span_image_algebraMap (F := F) (K := K),
    show (algebraMap F K ∘ ·) = LinearMap.piMap fun _ ↦ Algebra.linearMap F K from rfl,
    ← map_coe, map_span, span_span_of_tower, ← Set.range_comp]
  rfl

theorem Matrix.ker_mulVecLin_map_eq_span_image_ker_mulVecLin
    {m n : Type*} [Fintype n] {F K : Type*} [Field F] [Field K] [Algebra F K]
    (M : Matrix m n F) :
    LinearMap.ker (M.map (algebraMap F K)).mulVecLin =
    span K ((algebraMap F K ∘ ·) '' LinearMap.ker M.mulVecLin) := by
  refine .symm <| eq_of_le_of_finrank_eq (span_le.mpr <| Set.image_subset_iff.mpr fun x hx ↦
    funext fun i ↦ ?_) ?_
  · convert congr(algebraMap F K <| $hx i) <;> simp [mulVec_eq_sum, Algebra.smul_def]
  have h1 := M.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (M.map (algebraMap F K)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin_eq_rank, Module.finrank_pi] at h1 h2
  rw [rank_map] at h2
  rw [finrank_span_image_algebraMap]
  grind

end ker_mulVecLin_map

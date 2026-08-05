module

public import QSeriesLib.LinearAlgebra.PolyhedralCone
public import QSeriesLib.LinearAlgebra.QuadraticForm.Basic
import QSeriesLib.LinearAlgebra.QuadraticForm.Topology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Quadratic forms over ℝ -/

@[expose] public section

open Real NNReal PolyhedralCone

theorem sphere_inter_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hs : ∀ x ∈ S, ‖x‖⁻¹ • x ∈ S) :
    (Metric.sphere 0 1 ∩ (S : Set E)).Nonempty ↔ ¬S ⊆ {0} := by
  by_cases hss : S ⊆ {0}
  · rw [eq_true hss, not_true, iff_false, Set.not_nonempty_iff_eq_empty,
      Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain rfl := hss hx.2
    simp at hx
  · obtain ⟨x, hxs, hx0⟩ := Set.not_subset.mp hss
    rw [Set.mem_singleton_iff] at hx0
    rw [eq_true hss, iff_true]
    exact ⟨‖x‖⁻¹ • x, by simp [← algebraMap_smul ℝ, norm_smul, hx0], hs _ hxs⟩

namespace QuadraticForm

theorem exists_norm_le_real_of_posDefOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hs : ∀ x ∈ S, ‖x‖⁻¹ • x ∈ S) (hcs : IsClosed S)
    {Q : QuadraticForm ℝ E} (hQ : Q.PosDefOn S) (i : ℝ) :
    ∃ M > 0, ∀ x ∈ S, Q x ≤ i → ‖x‖ ≤ M := by
  by_cases hss : S ⊆ {0}
  · refine ⟨1, by grind, fun x hx ↦ ?_⟩
    obtain rfl := hss hx
    simp
  obtain hi | hi := le_or_gt i 0
  · refine ⟨1, one_pos, fun x hxs hxi ↦ ?_⟩
    obtain rfl := (hQ.le_zero_iff hxs).mp <| hxi.trans hi
    simp
  have := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := E)
  obtain ⟨x, hxs, hx⟩ := isCompact_sphere (0 : E) 1 |>.inter_right hcs
    |>.exists_isMinOn (sphere_inter_nonempty hs |>.mpr hss) Q.continuous.continuousOn
  have hqx : 0 < Q x := hQ x hxs.2 <| ne_zero_of_mem_sphere (by grind) ⟨_, hxs.1⟩
  refine ⟨√(i / Q x), by positivity, fun y hys hqy ↦ ?_⟩
  obtain rfl | hy := eq_or_ne y 0
  · simp
  have key : ‖y‖⁻¹ • y ∈ Metric.sphere 0 1 := by simp [norm_smul, hy]
  replace key := isMinOn_iff.mp hx _ ⟨key, hs _ hys⟩
  grw [ QuadraticMap.map_smul, hqy, ← sq, inv_pow, smul_eq_mul, le_inv_mul_iff₀ (by positivity),
    ← le_div_iff₀ (by positivity), ← le_sqrt (by positivity) (by positivity)] at key
  exact key

theorem exists_norm_le_real_of_posDef
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : QuadraticForm ℝ E} (hQ : Q.PosDef) (i : ℝ) :
    ∃ M > 0, ∀ x, Q x ≤ i → ‖x‖ ≤ M := by
  simpa using exists_norm_le_real_of_posDefOn (S := .univ) (by simp) (by simp) (hQ.posDefOn _) i

theorem exists_bound_real_of_posDefOn_polyhedralCone
    {n : Type*} [Fintype n] {Q : QuadraticForm ℝ (n → ℝ)} {S : Set (n → ℝ)} (hQ : Q.PosDefOn S)
    {ι : Type*} (L : ι → n → ℝ) (hs : S = polyhedralCone L) (m : ℝ) :
    ∃ M > 0, ∀ x ∈ S, Q x ≤ m → ∀ i, |x i| ≤ M := by
  classical
  obtain ⟨M, hm0, hm⟩ := exists_norm_le_real_of_posDefOn
    (hs ▸ fun _ hx ↦ smul_mem_polyhedralCone _ hx (by positivity))
    (hs ▸ isClosed_polyhedralCone L) hQ m
  exact ⟨M, hm0, by simpa [pi_norm_le_iff_of_nonneg hm0.le] using hm⟩

theorem exists_bound_real_of_posDef
    {n : Type*} [Finite n] {Q : QuadraticForm ℝ (n → ℝ)} (hQ : Q.PosDef) (i : ℝ) :
    ∃ M > 0, ∀ x, Q x ≤ i → ∀ j, |x j| ≤ M := by
  have := Fintype.ofFinite n
  simpa using exists_bound_real_of_posDefOn_polyhedralCone (S := .univ) (hQ.posDefOn _)
    Fin.elim0 (by simp) i

theorem posDefOn_real_iff_inter_sphere
    {n : Type*} [Fintype n] {Q : QuadraticForm ℝ (n → ℝ)}
    {S : Set (n → ℝ)} (hS : ∀ x ∈ S, ‖x‖⁻¹ • x ∈ S) :
    Q.PosDefOn S ↔ Q.PosDefOn (Metric.sphere 0 1 ∩ S) := by
  simp_rw [QuadraticMap.posDefOn_def]
  refine ⟨by grind, fun h x hxs hx0 ↦ ?_⟩
  have := h _ ⟨by simp [norm_smul, *], hS _ hxs⟩ (by simpa)
  simpa [QuadraticMap.map_smul, *]

end QuadraticForm

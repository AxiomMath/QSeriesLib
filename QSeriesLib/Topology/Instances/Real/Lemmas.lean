module

import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Lemmas about the topology on `ℝ`
-/

@[expose] public section

theorem closure_image_Ici_rat_real (q : ℚ) :
    closure ((↑) '' Set.Ici q) = Set.Ici (q : ℝ) := by
  convert closure_ordConnected_inter_rat (Set.ordConnected_Ici (a := (q : ℝ))) _ using 1
  · congr!; aesop
  · exact (closure_Ici _).symm
  · exact ⟨q, le_refl (q : ℝ), q + 1, show (q : ℝ) ≤ _ by linarith, by simp⟩

theorem closure_image_Ici_pi_rat_real {n : Type*} :
    closure (((↑) ∘ ·) '' Set.Ici (0 : n → ℚ)) = Set.Ici (0 : n → ℝ) := by
  simp_rw [← Set.pi_univ_Ici, Pi.zero_apply, ← Rat.cast_zero (α := ℝ),
    ← closure_image_Ici_rat_real, ← closure_pi_set, ← Set.piMap_image_univ_pi]
  rfl

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi

/-! # Finite types and dependent functions
-/

@[expose] public section

open Fin Finset

namespace Fintype

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

@[simp]
theorem map_arrowCongr_piFinset (e : α ≃ β) (s : α → Finset γ) :
    map (e.arrowCongr (.refl γ)).toEmbedding (piFinset (s ·)) = piFinset (s <| e.symm ·) := by
  ext; simp [e.surjective.forall]

theorem map_arrowCongr_piFinset_const (e : α ≃ β) (s : Finset γ) :
    map (e.arrowCongr (.refl γ)).toEmbedding (piFinset fun _ ↦ s) = piFinset fun _ ↦ s := by simp

theorem piFinset_fin_succ {n : ℕ} {s : Fin (n + 1) → Finset γ} :
    piFinset s = map (consEquiv _).toEmbedding (s 0 ×ˢ piFinset (tail s)) := by
  ext; simp [Fin.forall_fin_succ, Fin.tail]

theorem piFinset_fin_zero {s : Fin 0 → Finset γ} :
    piFinset s = {elim0} := by
  ext; simp [funext_iff]

end Fintype

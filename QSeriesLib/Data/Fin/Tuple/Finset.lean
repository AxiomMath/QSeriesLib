module

import QSeriesLib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Pi

/-! # Finsets of `Fin n` tuples
-/

@[expose] public section

open Fin Finset

namespace Fintype

variable {n : ℕ} {γ M : Type*} [AddCommMonoid M]

theorem sum_piFinset_fin_succ {s : Fin (n + 1) → Finset γ} {g : (Fin (n + 1) → γ) → M} :
    ∑ f ∈ piFinset s, g f = ∑ a ∈ s 0, ∑ f ∈ piFinset (tail s), g (Fin.cons a f) := by
  rw [piFinset_fin_succ, sum_map, sum_product]
  rfl

theorem sum_piFinset_fin_zero {g : (Fin 0 → γ) → M} (v : Fin 0 → Finset γ) :
    ∑ f ∈ piFinset v, g f = g elim0 := by
  rw [piFinset_fin_zero, sum_singleton]

end Fintype

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-! # Lattice folds over a `Finset`
-/

@[expose] public section

open Finset

namespace Fin

theorem finsetSup_of_antitone {α : Type*} [SemilatticeSup α] [OrderBot α]
    {n : ℕ} [NeZero n] {f : Fin n → α} (hr : Antitone f) :
    univ.sup f = f 0 :=
  le_antisymm (Finset.sup_le fun i _ ↦ hr (Fin.zero_le i)) (Finset.le_sup <| mem_univ 0)

end Fin

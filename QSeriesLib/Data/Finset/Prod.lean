module

public import Mathlib.Data.Finset.Prod
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Product of finsets
-/

@[expose] public section

namespace Finset

theorem filter_offDiag_lt_eq {α : Type*} [Preorder α] [DecidableLT α] (s : Finset α) :
    {p ∈ s.offDiag | p.1 < p.2} = {p ∈ s ×ˢ s | p.1 < p.2} := by
  simp +contextual [Finset.ext_iff, ne_of_lt]

end Finset

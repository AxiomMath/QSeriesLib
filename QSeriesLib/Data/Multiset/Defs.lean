module

import QSeriesLib.Data.List.Perm.Basic
import QSeriesLib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Cofinite

/-! # Multiset definitions
-/

@[expose] public section

open Filter

namespace Filter

@[simp] theorem map_multisetOfList_cofinite {α : Type*} :
    map (Multiset.ofList (α := α)) cofinite = cofinite := by
  refine le_antisymm (map_cofinite_le_iff.mpr ?_) Quot.mk_surjective.le_map_cofinite
  rintro ⟨L⟩
  exact L.finite_of_perm.subset fun _ ↦ by simp [List.perm_comm]

end Filter

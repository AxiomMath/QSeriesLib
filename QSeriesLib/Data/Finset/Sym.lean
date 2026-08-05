module

import QSeriesLib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym

/-! # Symmetric powers of finsets
-/

@[expose] public section

namespace Sym2

theorem filter_sym2_isDiag {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    s.sym2.filter IsDiag = s.image diag := by
  simp [Finset.ext_iff, mk_surjective.forall]
  grind

end Sym2

theorem List.sym2_toFinset {α : Type*} [DecidableEq α] (l : List α) :
    l.toFinset.sym2 = l.sym2.toFinset := by
  rw [List.toFinset, List.toFinset, Finset.sym2_toFinset, Multiset.sym2_coe]

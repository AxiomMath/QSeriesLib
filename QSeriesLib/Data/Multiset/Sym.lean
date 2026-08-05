module

public import Mathlib.Data.Multiset.Sym

/-! # Symmetric powers of multisets
-/

@[expose] public section

namespace Multiset
variable {α : Type*}

theorem sym2_add (s t : Multiset α) :
    (s + t).sym2 = s.sym2 + t.sym2 + (s ×ˢ t).map Sym2.mk.uncurry := by
  induction t using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp [sym2_cons, ih, Function.comp_def]
    simp [add_assoc, add_comm, add_left_comm, Sym2.eq_swap]

end Multiset

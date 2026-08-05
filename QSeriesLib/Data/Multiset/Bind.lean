module

public import Mathlib.Data.Multiset.Bind

/-! # `Multiset.bind`
-/

@[expose] public section

namespace Multiset
variable {α β M : Type*} [AddCommMonoid M]

theorem sum_map_product_eq_sum_sum (s : Multiset α) (t : Multiset β) (f : α × β → M) :
    (map f (s ×ˢ t)).sum = (map (fun i ↦ (map (fun j ↦ f (i, j)) t).sum) s).sum := by
  induction s using Multiset.induction <;> simp_all

end Multiset

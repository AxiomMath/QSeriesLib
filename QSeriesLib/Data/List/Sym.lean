module

public import Mathlib.Data.List.Sym

/-! # Symmetric powers of lists
-/

@[expose] public section

namespace List
variable {α : Type*}

@[simp] theorem sym2_nil : (@nil α).sym2 = [] := rfl

@[simp] theorem sym2_singleton (x : α) : [x].sym2 = [s(x, x)] := rfl

@[simp] theorem sym2_pair (x y : α) : [x, y].sym2 = [s(x, x), s(x, y), s(y, y)] := rfl

end List

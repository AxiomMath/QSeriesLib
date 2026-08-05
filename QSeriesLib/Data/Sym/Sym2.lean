module

public import Mathlib.Data.Sym.Sym2

/-! # Unordered pairs `Sym2`
-/

@[expose] public section

namespace Sym2

@[simp] theorem diag_apply {α : Type*} (x : α) : diag x = s(x, x) := rfl

end Sym2

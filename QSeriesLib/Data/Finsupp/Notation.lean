module

public import Mathlib.Data.Finsupp.Notation
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Notation for `Finsupp`
-/

@[expose] public section

namespace Finsupp

variable {α : Type*} [Zero α]

theorem fin_two_eq (f : Fin 2 →₀ α) :
    f = fun₀ | 0 => f 0 | 1 => f 1 := by simp [Finsupp.ext_iff]

theorem fin_two (f : Fin 2 →₀ α) :
    ∃ x y, f = fun₀ | 0 => x | 1 => y := by simp [Finsupp.ext_iff]

theorem fin_two_zero (x y : α) :
    (fun₀ | 0 => x | 1 => y : Fin 2 →₀ α) 0 = x := by simp

theorem fin_two_one (x y : α) :
    (fun₀ | 0 => x | 1 => y : Fin 2 →₀ α) 1 = y := by simp

end Finsupp

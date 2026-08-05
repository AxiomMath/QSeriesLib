module

public import Mathlib.Data.Int.ModEq

/-! # Modular equivalence on `ℤ`
-/

@[expose] public section

namespace Int

theorem gcd_b_modEq (a b : ℕ) : b * a.gcdB b ≡ a.gcd b [ZMOD a] := by
  rw [Nat.gcd_eq_gcd_ab]
  nth_grw 2 [Int.modulus_modEq_zero (n := a)]
  simp

end Int

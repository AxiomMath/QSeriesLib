module

public import Mathlib.Data.Rat.Floor

/-! # Rational floor casts -/

@[expose] public section

namespace Rat

@[simp] theorem natFloor_cast {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorRing α] (x : ℚ) : ⌊(x : α)⌋₊ = ⌊x⌋₊ := by
  rw [← Int.floor_toNat, floor_cast, Int.floor_toNat]

end Rat

module

import QSeriesLib.Tactic.OfClass
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Inverses of power series
-/

@[expose] public section

namespace PowerSeries

@[simp]
theorem invOfUnit_C {R : Type*} [Ring R] (u : Rˣ) : invOfUnit (C ↑u) u = C ↑u⁻¹ := by
  rw [← (u.map (ofClass% C)).mul_right_inj]
  simpa [← map_mul] using mul_invOfUnit _ _ (by simp)

@[simp]
theorem invOfUnit_one_one {R : Type*} [Ring R] : invOfUnit (1 : R⟦X⟧) 1 = 1 := by
  simpa using invOfUnit_mul (1 : R⟦X⟧) 1 (by simp)

@[simp] theorem invOfUnit_ne_zero {R : Type*} [Ring R] [Nontrivial R]
    (φ : R⟦X⟧) (u : Rˣ) : φ.invOfUnit u ≠ 0 := fun h ↦ by
  simpa [Units.ne_zero] using congr(($h).constantCoeff)

end PowerSeries

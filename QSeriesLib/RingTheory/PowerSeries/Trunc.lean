module

import QSeriesLib.RingTheory.PowerSeries.Semiring
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Truncation of power series
-/

@[expose] public section

namespace PowerSeries
variable {R : Type*} [Semiring R]

@[ext low] theorem ext_trunc {f g : R⟦X⟧} (h : ∀ n, f.trunc n = g.trunc n) : f = g := by
  ext n
  rw [← coeff_coe_trunc_of_lt' n.lt_succ_self, h, coeff_coe_trunc_of_lt' n.lt_succ_self]

end PowerSeries

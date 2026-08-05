module

public import QSeriesLib.Data.Finsupp.Basic
public import Mathlib.Order.Preorder.Finsupp

/-! # Order on `Finsupp`
-/

@[expose] public section

namespace Finsupp
variable {ι α : Type*} [Zero α]

theorem min_mono [SemilatticeInf α] : Monotone (min : (ι →₀ α) → α) := by
  intro f g hfg
  obtain _ | _ := isEmpty_or_nonempty ι
  · simp
  · simpa [Finsupp.le_min_iff] using fun i ↦ f.min_le.trans (hfg i)

end Finsupp

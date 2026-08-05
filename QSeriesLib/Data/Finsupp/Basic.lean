module

import QSeriesLib.Tactic.OfClass
public import Mathlib.Data.Finsupp.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Basic lemmas on `Finsupp`
-/

@[expose] public section

namespace Finsupp
variable {ι α : Type*} [Zero α] (f : ι →₀ α) {i : ι} {a : α}

/-- The range of a finsupp, taking `0` into account. -/
noncomputable def range : Finset α :=
  open scoped Classical in
  if (ofClass% f.support) = Set.univ then f.frange else insert 0 f.frange

@[simp, grind =] theorem mem_range_iff : a ∈ f.range ↔ ∃ i, f i = a := by
  unfold Finsupp.range
  split_ifs <;> simp_all [Set.ext_iff] <;> grind

theorem apply_mem_range (i : ι) : f i ∈ f.range := by
  unfold Finsupp.range
  split_ifs <;> simp_all [Set.ext_iff, Classical.em]

@[grind =, grind .] theorem range_eq_empty : f.range = ∅ ↔ IsEmpty ι := by
  obtain h | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · simp_all [Finset.ext_iff, Set.ext_iff, Finsupp.range]
  · exact iff_of_false (Finset.ne_empty_of_mem <| f.apply_mem_range i) <| not_isEmpty_iff.mpr ⟨i⟩

@[simp] theorem range_eq_empty_of_isEmpty [IsEmpty ι] : f.range = ∅ := by
  rwa [Finsupp.range_eq_empty]

/-- The minimum of a finsupp, taking `0` into account. Returns the junk value `0` if the index type
is empty. -/
noncomputable def min [SemilatticeInf α] (f : ι →₀ α) : α :=
  (f.range.inf ((↑) : α → WithTop α)).getD 0

@[grind .] theorem min_le [SemilatticeInf α] : f.min ≤ f i := by
  unfold Finsupp.min
  obtain ⟨m, hm⟩ := Finset.inf_of_mem id (f.apply_mem_range i)
  have key : m ≤ f i := WithTop.coe_le_coe.mp <| hm ▸ Finset.inf_le (f.apply_mem_range i)
  simp_all [Option.getD]

@[grind =, grind .] theorem le_min_iff [SemilatticeInf α] [Nonempty ι] {b : α} :
    b ≤ f.min ↔ ∀ i, b ≤ f i := by
  unfold Finsupp.min
  refine Nonempty.elim ‹_› fun i ↦ ?_
  obtain ⟨m, hm⟩ := Finset.inf_of_mem id (f.apply_mem_range i)
  have key : b ≤ m ↔ ∀ i, b ≤ f i := by
    rw [← WithTop.coe_le_coe, ← hm, Finset.le_inf_iff]
    simp
  simp_all [Option.getD]

@[simp, grind =] theorem min_eq_of_isEmpty [SemilatticeInf α] [IsEmpty ι] : f.min = 0 := by
  simp [Finsupp.min, Option.getD]

end Finsupp

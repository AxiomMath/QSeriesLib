module

public import QSeriesLib.Data.List.Sort
public import Mathlib.Data.Finset.Sort

/-! # Sorting finsets

For stupid reasons, `Finset.sort` is not reducible.
-/

@[expose] public section

open List

namespace Finset

variable {α : Type*}

/-- Kernel-reducible version of `Finset.sort`. -/
def sortR (s : Finset α) (r : α → α → Prop := by exact fun a b => a ≤ b)
    [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r] : List α :=
  s.1.liftOn (insertionSortR r) fun _ _ h => by
    rw [insertionSortR_eq_insertionSort]
    exact ((perm_insertionSort _ _).trans <| h.trans (perm_insertionSort _ _).symm).eq_of_pairwise'
      (pairwise_insertionSort _ _) (pairwise_insertionSort _ _)

@[simp] theorem sortR_eq_sort : @sortR = @sort := by
  unfold sortR sort Multiset.sort
  simp_rw [insertionSortR_eq_insertionSort, mergeSort_eq_insertionSort]

example : sortR {3, 4} = [3, 4] := by decide +kernel

end Finset

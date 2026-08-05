module

public import Mathlib.Data.List.Sort

/-! # Sorting lists

For stupid reasons, `List.mergeSort` and `List.insertionSort` are not reducible.
-/

@[expose] public section

namespace List

variable {α : Type*}

/-- Kernel-reducible version of `orderedInsert`. -/
def orderedInsertR (r : α → α → Prop := by exact (· ≤ ·)) [DecidableRel r] (a : α) :
    List α → List α
  | [] => [a]
  | b :: l => if r a b then a :: b :: l else b :: orderedInsertR r a l

/-- Kernel-reducible version of `insertionSort`. -/
def insertionSortR (r : α → α → Prop := by exact (· ≤ ·)) [DecidableRel r] :
    List α → List α := foldr (orderedInsertR r) []

example :
    insertionSortR (fun m n => m / 10 ≤ n / 10) [5, 27, 221, 95, 17, 43, 7, 2, 98, 567, 23, 12] =
      [5, 7, 2, 17, 12, 27, 23, 43, 95, 98, 221, 567] := rfl

@[simp] theorem orderedInsertR_eq_orderedInsert : @orderedInsertR = @orderedInsert := by
  ext _ _ _ a l : 5
  induction l with
  | nil => simp [orderedInsertR]
  | cons b l ih => simp [orderedInsertR, ih]

@[simp] theorem insertionSortR_eq_insertionSort : @insertionSortR = @insertionSort := by
  ext _ _ _ l : 4
  induction l with
  | nil => simp [insertionSortR]
  | cons h t ih => simp [insertionSortR, ← ih]

end List

module

public import QSeriesLib.Data.Finset.Sort
public import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Nat.SuccPred

/-! # Concrete algorithm to decide closure for naturals -/

@[expose] public section

open AddSubmonoid

namespace Nat

/-- An algorithm to check if a number is in the AddSubmonoid-closure of a list of numbers. -/
def memClosure : (L : List ℕ) → (g : ℕ) → Bool
  | [], g => g == 0
  | h :: L, g => (List.range (g / h + 1)).any fun i ↦ memClosure L (g - i * h)

/-- Induction step for `memClosure_iff`. -/
theorem mem_closure_insert_iff {s : Set ℕ} {h g : ℕ} :
    g ∈ closure (insert h s) ↔ (∃ x ≤ g / h, g - x * h ∈ closure s) := by
  rw [← Set.singleton_union, closure_union, mem_sup]
  simp only [mem_closure_singleton, smul_eq_mul, exists_exists_eq_and]
  obtain rfl | h0 := eq_or_ne h 0
  · simp
  refine ⟨fun ⟨i, y, hy, hg⟩ ↦ ⟨i, ?_, by grind⟩, fun ⟨i, hi, hg⟩ ↦ ⟨i, _, hg,
    Nat.add_sub_cancel' <| Nat.mul_le_of_le_div _ _ _ hi⟩⟩
  grw [← hg, mul_comm, Nat.mul_add_div (by grind), ← Nat.le_add_right]

/-- Correctness theorem for `memClosure`. -/
theorem memClosure_iff {L : List ℕ} {g : ℕ} :
    memClosure L g ↔ g ∈ closure {x | x ∈ L} := by
  induction L generalizing g with
  | nil => simp [memClosure]
  | cons h L ih =>
    simp only [memClosure, List.mem_cons, Set.ofPred_or, Set.ofPred_eq_eq_singleton]
    simp [ih, mem_closure_insert_iff]

theorem mem_closure_finset_nat_iff {d : Finset ℕ} {g : ℕ} :
    g ∈ closure (d : Set ℕ) ↔ memClosure d.sortR g := by
  simp [memClosure_iff]

instance (d : Finset ℕ) : DecidablePred (· ∈ closure (d : Set ℕ)) := fun _ ↦
  decidable_of_bool _ mem_closure_finset_nat_iff.symm

example : 5 ∉ closure ({3, 4} : Finset ℕ) := by decide +kernel

end Nat

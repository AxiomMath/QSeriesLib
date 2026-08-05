module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Prod
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Big operators over a `Finset` (definitions)
-/

@[expose] public section

open Finset

theorem Finset.sum_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    {M : Type*} [AddCommMonoid M] (f : α × α → M) :
    ∑ p with p.1 = p.2, f p = ∑ i, f (i, i) :=
  .symm <| sum_bij (fun i _ ↦ (i, i)) (by simp) (by simp) (by simp) (by simp)

theorem Fin.sum_superdiagonal {k : ℕ}
    {M : Type*} [AddCommMonoid M] (f : Fin (k + 1) × Fin (k + 1) → M) :
    ∑ p with p.1.val + 1 = p.2.val, f p = ∑ i : Fin k, f (i.castSucc, i.succ) :=
  .symm <| sum_bij (fun i _ ↦ (i.castSucc, i.succ)) (by simp) (by simp)
    (fun p hp ↦ ⟨⟨p.1.val, by simp_all; omega⟩, by simp [mem_filter.1 hp]⟩) (by simp)

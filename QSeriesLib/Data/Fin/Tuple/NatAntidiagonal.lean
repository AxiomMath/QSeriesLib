module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Antidiagonals of natural number tuples
-/

@[expose] public section

open Finset

namespace Finset.Nat

theorem antidiagonalTuple_succ (k n : ℕ) :
    Nat.antidiagonalTuple (k + 1) n =
      (antidiagonal n).biUnion fun p ↦ (Nat.antidiagonalTuple k p.2).image (Fin.cons p.1) := by
  simp [Finset.ext_iff, (Fin.consEquiv _).surjective.forall, Nat.mem_antidiagonalTuple,
    Fin.consEquiv]

/-- Sum over `antidiagonalTuple (k+1)` decomposes into a double sum via `Fin.cons`. -/
lemma sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (k n : ℕ)
    (f : (Fin (k + 1) → ℕ) → M) :
    ∑ x ∈ Nat.antidiagonalTuple (k + 1) n, f x =
      ∑ p ∈ antidiagonal n, ∑ x ∈ Nat.antidiagonalTuple k p.2, f (Fin.cons p.1 x) := by
  rw [antidiagonalTuple_succ, sum_biUnion, sum_congr rfl fun _ _ ↦ sum_image (by simp)]
  simp [pairwiseDisjoint_iff, Finset.nonempty_def, Nat.mem_antidiagonalTuple]
  grind

end Finset.Nat

module

import QSeriesLib.Data.Fin.Tuple.NatAntidiagonal
import QSeriesLib.NumberTheory.QTheory.Basic
public import QSeriesLib.NumberTheory.QTheory.Defs
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Topology.MetricSpace.Bounded

/-! # q-Vandermonde identity

The q-binomial coefficient of a sum decomposes as a weighted sum over compositions.
-/

@[expose] public section

open Finset

variable {α : Type*} [CommSemiring α] (q : α)

/-- The 2-part version of **q-Vandermonde identity**: decomposing `qChoose q (m + n) r` as a sum
indexed over `{(x, y) | x + y = r}`. -/
theorem qChoose_add (m n r : ℕ) : qChoose q (m + n) r =
    ∑ p ∈ Finset.antidiagonal r, q ^ ((m - p.1) * p.2) * qChoose q m p.1 * qChoose q n p.2 := by
  induction m generalizing r with
  | zero =>
    rw [sum_eq_single (0, r) (by simp [qChoose_zero_fst]; grind) (by simp)]
    simp
  | succ m ih =>
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [add_right_comm, qChoose_succ_succ, ih, ih, Nat.sum_antidiagonal_succ,
        Nat.sum_antidiagonal_succ]
      simp_rw [qChoose_succ_succ]
      trans q ^ ((m + 1) * (r + 1)) * qChoose q n (r + 1) +
        (∑ x ∈ antidiagonal r, q ^ ((m - x.1) * x.2) * qChoose q m x.1 * qChoose q n x.2 +
          ∑ x ∈ antidiagonal r, q ^ (r + 1 + (m - (x.1 + 1)) * x.2) * qChoose q m (x.1 + 1) *
            qChoose q n x.2)
      · simp [mul_sum, mul_add]
        ring_nf
      trans q ^ ((m + 1) * (r + 1)) * qChoose q n (r + 1) +
        (∑ x ∈ antidiagonal r, q ^ ((m - x.1) * x.2) * qChoose q m x.1 * qChoose q n x.2 +
          ∑ x ∈ antidiagonal r, q ^ ((m - x.1) * x.2 + (x.1 + 1)) * qChoose q m (x.1 + 1) *
            qChoose q n x.2)
      · congr 2
        refine sum_congr rfl fun x hx ↦ ?_
        rw [mem_antidiagonal] at hx
        by_cases x.1 + 1 ≤ m
        · have : m - (x.1 + 1) + 1 = m - x.1 := by omega
          grind
        · simp_all
      simp [sum_add_distrib, mul_add, add_mul]
      ring_nf

/-- **q-Vandermonde identity**: the q-binomial coefficient of a sum decomposes as a weighted sum
over compositions. -/
theorem qChoose_sum {k : ℕ} (n : Fin k → ℕ) (R : ℕ) (q : α) :
    qChoose q (∑ i, n i) R =
      ∑ r ∈ Nat.antidiagonalTuple k R,
        q ^ (∑ i : Fin k, ∑ j : Fin k with i < j, (n i - r i) * r j) *
        ∏ i : Fin k, qChoose q (n i) (r i) := by
  induction k generalizing R with
  | zero => obtain _ | R := R <;> simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, qChoose_add, Nat.sum_antidiagonalTuple_succ]
    congr! with p hp
    rw [ih, mul_sum]
    congr! 1 with x hx
    rw [Nat.mem_antidiagonalTuple] at hx
    rw [mul_mul_mul_comm, ← pow_add]
    congr 2
    · simp [← mul_sum, sum_filter, Fin.sum_univ_succ, hx]
    · rw [Fin.prod_univ_succ]; rfl

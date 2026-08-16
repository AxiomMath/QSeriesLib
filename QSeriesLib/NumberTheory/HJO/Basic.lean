module

public import QSeriesLib.NumberTheory.HJO.Defs
public meta import QSeriesLib.NumberTheory.HJO.Defs
public import QSeriesLib.NumberTheory.NumericalSemigroup.Meta
import QSeriesLib.NumberTheory.QTheory.Nonarchimedean
import QSeriesLib.RingTheory.PowerSeries.Inverse
import Std.Tactic.BVDecide.Normalize.Prop

/-!

# Main results

- `HJO.comm` shows `(a, b) ↔ (b, a)`.
- `HJO.one_left` for the case `(a, b) = (1, b)`.

-/

@[expose] public section

open NumericalSemigroup

namespace HJO

section tactics
open Lean Meta Qq

/-- Simproc to reduce `U a b n` for concrete values of `a`, `b`, and `n`. -/
dsimproc ↓ reduce_U (U _ _ _) := fun e ↦ do
  let ⟨1, ~q(ℤ), ~q(U $aE $bE $nE)⟩ ← inferTypeQ e | return .continue
  let some a ← (evalNat aE).run | return .continue
  let some b ← (evalNat bE).run | return .continue
  let some n := nE.int? | return .continue
  return .done <| mkIntLit <| uFast a b n

/-- Simproc to reduce `qMatrix a b n₁ n₂` for concrete values of `a`, `b`, `n₁`, and `n₂`. -/
dsimproc ↓ reduce_qMatrix (qMatrix _ _ _ _ _) := fun e ↦ do
  let ⟨1, ~q(ℤ), ~q(qMatrix $gE $aE $bE ⟨$n₁E, _⟩ ⟨$n₂E, _⟩)⟩ ← inferTypeQ e | return .continue
  let some a ← (evalNat aE).run | return .continue
  let some b ← (evalNat bE).run | return .continue
  let some n₁ ← (evalNat n₁E).run | return .continue
  let some n₂ ← (evalNat n₂E).run | return .continue
  return .done <| mkIntLit <| uFast a b (n₂ - n₁)

example : U 3 4 5 = -1 := by simp only [↓reduce_U]
example : U 4 3 5 = -1 := by simp only [↓reduce_U]
example : qMatrix {1, 2, 5} 3 4 ⟨1, by decide⟩ ⟨5, by decide⟩ = -1 := by simp only [↓reduce_qMatrix]

/-- A simproc to reduce `extend n i` for `n : (finspan {a, b}).gaps → ℤ` where `a, b, i` are
concrete values. -/
dsimproc ↓ reduce_extend_gaps_finspan_pair (extend _ _) := fun e ↦ do
  let ⟨1, ~q(ℤ), ~q(@extend (finspan {$aE, $bE}).gaps $n $iE)⟩ ← inferTypeQ e | return .continue
  let some a ← (evalNat aE).run | return .continue
  let some b ← (evalNat bE).run | return .continue
  let some i := iE.nat? | return .continue
  have res := memGapsPair? a b i
  return .done <| if res then q($n $(mkGapsPairLitQ aE bE i)) else q(0)

variable (n : (finspan {3, 3 * 2 + 1}).gaps → ℤ) in
example : extend n 5 = n g%5 := by simp only [↓reduce_extend_gaps_finspan_pair]

end tactics

theorem U_eq_zero_of_neg {a b : ℕ} {n : ℤ} (hn : n < 0) : U a b n = 0 := by
  grind [U]

theorem qMatrix_apply {G a b i j} : qMatrix G a b i j = U a b (j - i) := rfl

/-- Given an enumeration of `G`, which is a bijection `f : α → G`, we obtain an explicit
formula for `Q G a b v`. -/
theorem Q'_eq_of_bijective {G : Finset ℕ} {α : Type*} [Fintype α]
    {f : α → G} (hf : f.Bijective) {a b} {v : G → ℤ} :
    Q' G a b v = ∑ i, ∑ j, qMatrix G a b (f i) (f j) * v (f i) * v (f j) := by
  simp_rw [Q', Matrix.toQuadraticForm_eq_sum_sum, ← hf.sum_comp]

section extend
variable {G : Finset ℕ} {n : G → ℤ} {i : ℕ}

theorem extend_subtype (n : G → ℤ) (i : G) : n i = extend n i := .symm <| dite_eq_left i.2
theorem extend_of_mem (h : i ∈ G) : extend n i = n ⟨i, h⟩ := dite_eq_left h
@[simp] theorem extend_of_not_mem (h : i ∉ G) : extend n i = 0 := dite_eq_right h

theorem extend_gaps_zero {s : NumericalSemigroup} {n : s.gaps → ℤ} : extend n 0 = 0 :=
  extend_of_not_mem (by simp)

end extend

section extendNat
variable {G : Finset ℕ} {n : G → ℕ} {i : ℕ}

theorem extendNat_subtype (n : G → ℕ) (i : G) : n i = extendNat n i := .symm <| dite_eq_left i.2
theorem extendNat_of_mem (h : i ∈ G) : extendNat n i = n ⟨i, h⟩ := dite_eq_left h
@[simp] theorem extendNat_of_not_mem (h : i ∉ G) : extendNat n i = 0 := dite_eq_right h

theorem extendNat_gaps_zero {s : NumericalSemigroup} {n : s.gaps → ℕ} : extendNat n 0 = 0 :=
  extendNat_of_not_mem (by simp)

end extendNat

section comm

theorem multiplicand_swap (G a b) : multiplicand G a b = multiplicand G b a := by
  unfold multiplicand
  ext : 2
  rw [add_comm, mul_right_comm]

theorem U_swap (a b) : U a b = U b a := by
  unfold U
  ext : 1
  rw [sub_right_comm, add_comm (a : ℤ)]

theorem qMatrix_swap (G a b) : qMatrix G a b = qMatrix G b a := by
  unfold qMatrix
  ext : 2
  simp [U_swap]

theorem Q'_swap (G a b) : Q' G a b = Q' G b a := by
  unfold Q'
  rw [qMatrix_swap]

theorem Z'_swap (G a b) : Z' G a b = Z' G b a := by
  unfold Z'
  rw [multiplicand_swap, Q'_swap]

theorem negR_swap (a b n) : negR a b n = negR b a n := by
  unfold negR
  rw [min_comm a, add_comm a, show (a * n : ℤ) = (b + a : ℕ) * n - b * n by simp; ring,
    Int.mul_sub_bmod_self_left, Int.neg_bmod, apply_ite Int.natAbs, Int.natAbs_neg, ite_self]

theorem charge_swap (a b) : charge a b = charge b a := by
  unfold charge
  simp [negR_swap]

theorem comm (a b : ℕ) : Conjecture a b ↔ Conjecture b a := by
  unfold Conjecture Z
  rw [Z'_swap, charge_swap]
  simp only [Finset.pair_comm]

end comm

section small_cases

variable (b : ℕ)

@[simp] theorem negR_one_left (n) : negR 1 b n = 0 := by
  unfold negR
  obtain rfl | hb := eq_or_ne b 0
  · simp
  have h1b : 1 ≤ b := by grind
  rw [min_eq_left h1b, Nat.cast_one, one_mul]
  by_cases hdvd : 1 + b ∣ n
  · have hmod := Int.dvd_iff_bmod_eq_zero.mp <| Int.natCast_dvd_natCast.mpr hdvd
    simp [hmod, hdvd]
  · simp [hdvd]

@[simp] theorem Q_empty_fst (a b) : Q' ∅ a b = 0 := by
  simp [Q', Subsingleton.elim (qMatrix ∅ a b) 0]

@[simp] theorem Z'_empty_fst (a b) : Z' ∅ a b = 1 := by
  unfold Z'
  open scoped PowerSeries.DiscreteTopology in
  rw [tsum_eq_sum (s := {0}) (by grind)]
  simp

theorem one_left : Conjecture 1 b := by
  simp [Conjecture, Z, charge]

/-- The gaps are `![1, 2, 5]`. -/
theorem Q_three_four (v : (finspan {3, 4}).gaps → ℤ) :
    Q 3 4 v = v g%1 ^ 2 + v g%2 ^ 2 + v g%5 ^ 2 + v g%1 * v g%2 - v g%1 * v g%5 := by
  rw [Q, Q'_eq_of_bijective (ThreeOne.toGaps_bijective 1)]
  simp [Fin.sum_univ_succ]
  ring

/-- The gaps are `![1, 4, 2, 5, 8, 11]`. -/
theorem Q_three_seven (v : (finspan {3, 7}).gaps → ℤ) :
    Q 3 7 v =
    v g%1 ^ 2 + v g%2 ^ 2 + v g%4 ^ 2 + v g%5 ^ 2 + v g%8 ^ 2 + v g%11 ^ 2 +
    v g%1 * v g%2 - v g%1 * v g%8 + v g%2 * v g%4 + v g%4 * v g%5 - v g%4 * v g%11 -
    v g%2 * v g%11 := by
  rw [Q, Q'_eq_of_bijective (ThreeOne.toGaps_bijective 2)]
  simp [Fin.sum_univ_succ]
  ring

/-- The gaps are `![1, 4, 7, 2, 5, 8, 11, 14, 17]`. -/
theorem Q_three_ten (v : (finspan {3, 10}).gaps → ℤ) :
    Q 3 10 v =
    v g%1 ^ 2 + v g%2 ^ 2 + v g%4 ^ 2 + v g%5 ^ 2 + v g%7 ^ 2 + v g%8 ^ 2 +
    v g%11 ^ 2 + v g%14 ^ 2 + v g%17 ^ 2 +
    v g%1 * v g%2 - v g%1 * v g%11 +
    v g%2 * v g%4 - v g%2 * v g%14 + v g%4 * v g%5 - v g%4 * v g%14 +
    v g%5 * v g%7 - v g%5 * v g%17 + v g%7 * v g%8 - v g%7 * v g%17 := by
  rw [Q, Q'_eq_of_bijective (ThreeOne.toGaps_bijective 3)]
  simp [Fin.sum_univ_succ]
  ring

end small_cases

section cone

theorem support_multiplicand (G : Finset ℕ) (a b : ℕ) (i : G) :
    (multiplicand G a b · i).support =
    {n | extend n (i.val - (a + b)) ≤ n i ∧ extend n (i.val - a) ≤ n i ∧
      extend n (i.val - b) ≤ n i} := by
  ext n
  let : UniformSpace ℤ := ⊥
  open scoped PowerSeries.DiscreteTopology in
  have hxn : IsTopologicallyNilpotent (PowerSeries.X (R := ℤ)) := by simp
  simp_rw [Function.mem_support, multiplicand, mul_ne_zero_iff,
    extendedSelfQPochhammer, extendedSelfQPochhammerInv]
  open scoped PowerSeries.DiscreteTopology in
  simp [(isUnit_qPochhammer hxn hxn _).ne_zero, and_assoc]

theorem iInter_support_multiplicand_subset_cone
    (G : Finset ℕ) (a b : ℕ) (hG : G = (finspan {a, b}).gaps) :
    ⋂ i : G, (multiplicand G a b · i).support ⊆ cone' G a b := by
  by_cases! h : a.gcd b ≠ 1 ∨ a = 0
  · obtain rfl : G = ∅ := by
      obtain h | rfl := h
      · simpa [finspan, gcd_eq_nat_gcd, h] using hG
      · simpa using hG
    simp [cone']
  rintro n hn
  simp_rw [Set.mem_iInter, support_multiplicand, Set.mem_ofPred] at hn
  have h0n : 0 ≤ n := by
    have h0g : 0 ∉ G := by subst hG; simp
    simp_rw [Pi.le_def, Subtype.forall, Pi.zero_apply]
    rintro i hi
    induction i using Nat.strong_induction_on with | h i ih =>
    obtain hiab | habi := le_or_gt i (a + b)
    · simpa [extend, Nat.sub_eq_zero_of_le hiab, h0g] using (hn ⟨i, hi⟩).1
    have hia : i - a ∈ G := by
      subst hG
      exact sub_mem_gaps_of_mem hi (mem_finspan_of_mem (by simp)) (by omega)
    exact (ih (i - a) (by omega) hia).trans <| by simpa [extend, hia] using (hn ⟨i, hi⟩).2.1
  exact ⟨h0n, fun i hia ↦ by simpa [extend] using (hn ⟨_, hia⟩).2.1, fun i hib ↦ by
    simpa [extend] using (hn ⟨_, hib⟩).2.2⟩

end cone

end HJO

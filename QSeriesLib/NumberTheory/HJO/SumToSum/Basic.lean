module

import QSeriesLib.NumberTheory.HJO.Basic
public import QSeriesLib.NumberTheory.HJO.SumToSum.Defs
import QSeriesLib.NumberTheory.QTheory.Basic
import Mathlib.Algebra.Order.Star.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Sum-to-sum identities (basic)
-/

@[expose] public section

open Finset Fintype Polynomial NumericalSemigroup ThreeOne

namespace HJO.SumToSum
variable {k : ℕ} (r : Fin k → ℕ) (n : Fin (2 * k) → ℕ)

section extendedQChoose
variable {R : Type*} [CommSemiring R] {q : R}

theorem extendedQChoose_natCast (n r : ℕ) :
    extendedQChoose q n r = qChoose q n r := ite_eq_left (by simp)

@[simp] theorem extendedQChoose_of_nonneg {n r : ℤ} (hn : 0 ≤ n) (hr : 0 ≤ r) :
    extendedQChoose q n r = qChoose q n.toNat r.toNat := ite_eq_left (by grind)

@[simp] theorem extendedQChoose_of_neg_left {n r : ℤ} (hnr : n < 0 ∨ r < 0) :
    extendedQChoose q n r = 0 := ite_eq_right (by grind)

theorem extendedQChoose_X_eq_zero_iff {n r : ℤ} {R : Type*} [CommSemiring R] [Nontrivial R] :
    extendedQChoose (X : R[X]) n r = 0 ↔ (n < 0 ∨ r < 0 ∨ n < r) := by
  simp [extendedQChoose, qChoose_X_eq_zero_iff]
  grind

@[simp]
theorem extendedQChoose_X_ne_zero_iff {n r : ℤ} {R : Type*} [CommSemiring R] [Nontrivial R] :
    extendedQChoose (X : R[X]) n r ≠ 0 ↔ (0 ≤ r ∧ r ≤ n) := by
  rw [ne_eq, extendedQChoose_X_eq_zero_iff]
  grind

end extendedQChoose

namespace ThreeOne

section lhs_term

/-- Equivalence splitting `Fin (3k)` into free variables `Fin (2k)` and fixed variables `Fin k`. -/
def change (k : ℕ) : (Fin (2 * k) ⊕ Fin k) ≃ Fin (3 * k) :=
  (Equiv.sumCongr (.refl _) Fin.revPerm).trans <|
  finSumFinEquiv.trans <| finCongr (by omega)

theorem symm_change_apply (i : Fin (3 * k)) :
    (change k).symm i =
      if h : i.val < 2 * k then .inl ⟨i, by omega⟩ else .inr ⟨3 * k - (i + 1), by omega⟩ := by
  rw [Equiv.symm_apply_eq]
  split_ifs <;> simp [Fin.ext_iff, change]; omega

@[simp] lemma val_change_inl_lt_two_mul (i : Fin (2 * k)) :
    (change k (.inl i)).val < 2 * k := i.is_lt

@[simp] lemma two_mul_le_val_change_inr (i : Fin k) :
    2 * k ≤ (change k (.inr i)).val := by simp [change]

@[grind =] lemma change_inl (i : Fin (2 * k)) :
    change k (.inl i) = ⟨i, by omega⟩ := rfl

@[grind =] lemma change_inr (i : Fin k) :
    change k (.inr i) = ⟨3 * k - (i + 1), by omega⟩ := by
  simp [change, Fin.ext_iff]; omega

lemma three_mul_sub_val_change_inr_add_one (i : Fin k) :
    3 * k - (change k (.inr i) + 1) = i := by
  grind

@[grind =] lemma val_toGaps_change_inr (i : Fin k) :
    (toGaps k (change k (.inr i))).val = 6 * k - (3 * i + 1) := by grind

@[grind =] lemma int_val_toGaps_change_inr (i : Fin k) :
    ((toGaps k (change k (.inr i))).val : ℤ) = 6 * k - (3 * i + 1) := by grind

lemma val_toGaps_change_inr_sub_val_toGaps_change_inr (i j : Fin k) :
    ((toGaps k (change k (.inr i))).val - (toGaps k (change k (.inr j))).val : ℤ) =
    3 * (j - i) := by
  rw [int_val_toGaps_change_inr, int_val_toGaps_change_inr]
  grind

/-- Embedding from `Fin (2 * k) → ℕ` into `G → ℕ`,
filling in the last `k` gap variables with `r`. -/
def reindex (k : ℕ) (r : Fin k → ℕ) (n : Fin (2 * k) → ℕ)
    (j : (finspan {3, 3 * k + 1}).gaps) : ℕ :=
  (change k).symm (ofGaps k j) |>.elim n r

theorem reindex_injective : (reindex k r).Injective := by
  intro n₁ n₂ h
  funext j
  convert congr($h <| toGaps k <| change k <| .inl j) <;> simp [reindex]

@[simp] theorem reindex_apply_inl (i : Fin (2 * k)) :
    reindex k r n (toGaps k <| change k <| .inl i) = n i := by
  simp [reindex]

@[simp] theorem extend_reindex_apply_inl (i : Fin (2 * k)) :
    extendNat (reindex k r n) (toGaps k <| change k <| .inl i) = n i := by
  simp [← extendNat_subtype]

@[simp] theorem reindex_apply_inr (i : Fin k) :
    reindex k r n (toGaps k <| change k <| .inr i) = r i := by
  simp [reindex]

@[simp] theorem extend_reindex_apply_inr (i : Fin k) :
    extendNat (reindex k r n) (toGaps k <| change k <| .inr i) = r i := by
  simp [← extendNat_subtype]

/-- Embedding from `Fin (2 * k) → ℕ` into `G → ℕ`,
filling in the last `k` gap variables with `r`. -/
def reindexEmbedding (k : ℕ) (r : Fin k → ℕ) :
    (Fin (2 * k) → ℕ) ↪ ((finspan {3, 3 * k + 1}).gaps → ℕ) where
  toFun := reindex k r
  inj' := reindex_injective r

@[simp] theorem coe_reindexEmbedding : reindexEmbedding k r = reindex k r := rfl

theorem reindex_satisfies (i : Fin k) :
    extendNat ((reindex k r) n) (6 * k - (3 * i + 1)) = r i := by
  rw [← val_toGaps_change_inr, ← extendNat_subtype, reindex, ofGaps_toGaps,
    Equiv.symm_apply_apply, Sum.elim_inr]

/-- The summand of the lhs of `Conjecture`, parameterized by the `2 * k` free variables.
The last `k` gap variables are determined by `r`. -/
noncomputable def lhsReparam (k : ℕ) (r : Fin k → ℕ) (n : Fin (2 * k) → ℕ) : ℕ[X] :=
  lhsTermInner k r (finspan {3, 3 * k + 1}).gaps <| reindex k r n

theorem lhsTerm_eq_lhsTermInner (k : ℕ) (r : Fin k → ℕ) (n : Fin (2 * k) → ℕ) :
    lhsTerm k r (finspan {3, 3 * k + 1}).gaps (reindex k r n) =
      lhsTermInner k r (finspan {3, 3 * k + 1}).gaps (reindex k r n) :=
  ite_eq_left <| reindex_satisfies r n

/-- The per-variable bound for the 2k free variables.
- First `k` (index `j`): bounded by `r (k - (j + 1))`
- Next `k` (index `k + j`): bounded by `r (k - 1)` -/
def bound (k : ℕ) (r : Fin k → ℕ) (i : Fin (2 * k)) : ℕ :=
  if h : i.val < k then r ⟨k - (i + 1), by omega⟩ else r ⟨k - 1, by omega⟩

/-- The support of `lhsTerm` with per-variable bounds, in `G → ℕ` coordinates. -/
def lhsSupport (k : ℕ) (r : Fin k → ℕ) : Finset ((finspan {3, 3 * k + 1}).gaps → ℕ) :=
  piFinset fun j ↦ (change k).symm (ofGaps k j) |>.elim (range <| bound k r · + 1) ({r ·})

@[simp] lemma mem_lhsSupport_iff (k : ℕ) (r : Fin k → ℕ) (n : (finspan {3, 3 * k + 1}).gaps → ℕ) :
    n ∈ lhsSupport k r ↔ ∀ i : Fin (3 * k), if h : i.val < 2 * k then
        n (toGaps k i) ≤ bound k r ⟨i, by omega⟩
      else n (toGaps k i) = r ⟨3 * k - (i + 1), by omega⟩ := by
  simp_rw [lhsSupport, mem_piFinset, (toGaps_bijective k).surjective.forall,
    ofGaps_toGaps, (change k).surjective.forall, Equiv.symm_apply_apply]
  refine forall_congr' ?_
  simp_rw [Sum.forall, Sum.elim_inl, Sum.elim_inr, dite_eq_left (val_change_inl_lt_two_mul _),
    mem_range_succ_iff, change_inl, dite_eq_right (not_lt_of_ge <| two_mul_le_val_change_inr _),
    three_mul_sub_val_change_inr_add_one, mem_singleton]
  solve_by_elim

/-- The support of `lhsReparam` with per-variable bounds, in `Fin (2 * k) → ℕ` coordinates. -/
def lhsSupport' (k : ℕ) (r : Fin k → ℕ) : Finset (Fin (2 * k) → ℕ) :=
  piFinset (range <| bound k r · + 1)

/-- The lhs of `Conjecture`, summing over the `2 * k` free variables. -/
noncomputable def lhs' (k : ℕ) (r : Fin k → ℕ) : ℕ[X] :=
  ∑ n ∈ lhsSupport' k r, lhsReparam k r n

theorem support_lhsTerm (k : ℕ) (r : Fin k → ℕ) :
    (lhsTerm k r (finspan {3, 3 * k + 1}).gaps).support ⊆ lhsSupport k r := fun n hn ↦ by
  simp_rw [Function.mem_support, lhsTerm, ite_ne_right_iff, lhsTermInner,
    mul_ne_zero_iff, prod_ne_zero_iff, mem_range, qChoose_X_ne_zero_iff,
    extendedQChoose_X_ne_zero_iff, mem_univ, true_imp_iff, sub_nonneg,
    sub_le_sub_iff_right, Nat.cast_le] at hn
  simp_rw [mem_coe, mem_lhsSupport_iff, bound, extendNat_subtype n]
  intro i
  split_ifs with hi1 hi2
  · convert hn.2.2 ⟨i, hi2⟩ |>.2
    · simp [val_toGaps_apply, hi2]
    · rfl
  · let e : Fin (k + 1) → ℕ := (extendNat n <| 3 * · + 2)
    have := Fin.monotone_iff_le_succ (f := e) |>.mpr fun i ↦ hn.2.1.2 i i.is_lt
    convert this (a := ⟨i - k, by omega⟩) (b := .last k) (Fin.le_last _) using 1
    · rfl
    · simp [e, val_toGaps_apply, hi2]
    · simp [← hn.1, e, show 6 * k - (3 * (k - 1) + 1) = 3 * k + 2 by omega]
  · rw [← hn.1, val_toGaps_apply, ite_eq_right (by linarith)]
    simp; congr; omega

theorem map_reindexEmbedding_lhsSupport'_eq_lhsSupport (k : ℕ) (r : Fin k → ℕ) :
    (lhsSupport' k r).map (reindexEmbedding k r) = lhsSupport k r := by
  ext n
  simp [reindex, lhsSupport', mem_lhsSupport_iff, (toGaps_bijective k).surjective.forall,
      -Subtype.forall, ofGaps_toGaps, funext_iff, (change k).surjective.forall,
      change_inl, change_inr]
  simpa using ⟨by grind, fun h ↦ ⟨fun i ↦ n (toGaps k ⟨i, by omega⟩), by grind⟩⟩

theorem lhs_eq_lhs' (k : ℕ) (r : Fin k → ℕ) :
    ∑ᶠ m, lhsTerm k r (finspan {3, 3 * k + 1}).gaps m = lhs' k r := by
  unfold lhs' lhsReparam
  rw [finsum_eq_sum_of_support_subset _ (support_lhsTerm ..),
    ← map_reindexEmbedding_lhsSupport'_eq_lhsSupport, sum_map, coe_reindexEmbedding]
  simp only [lhsTerm_eq_lhsTermInner]

/-- A reparamtrized form of `Q`.

Note: Right now there is some infrastructure duplication with regards to `Q` vs. `qParam`.
-/
def qReparam (k : ℕ) (r : Fin k → ℕ) (n : Fin (2 * k) → ℕ) : ℤ :=
  ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
    U 3 (3 * k + 1) (toGaps k (change k <| .inl j) - toGaps k (change k <| .inl i)) *
      n i * n j +
  ∑ i : Fin k, ∑ j : Fin k, U 3 (3 * k + 1) (3 * (i - j)) * r i * r j +
  ∑ i : Fin (2 * k), ∑ j : Fin k,
    U 3 (3 * k + 1) (6 * k - (3 * j + 1) - toGaps k (change k <| .inl i)) * n i * r j

@[simp] theorem qMatrix_inr_inl_eq_zero {k : ℕ} (i : Fin k) (j : Fin (2 * k)) :
    qMatrix (finspan {3, 3 * k + 1}).gaps 3 (3 * k + 1)
      (toGaps k <| change k <| .inr i) (toGaps k <| change k <| .inl j) = 0 :=
  U_eq_zero_of_neg <| by simp [change_inr, change_inl, val_toGaps_apply]; grind

theorem Q_reindex_eq_qReparam :
    Q 3 (3 * k + 1) (reindex k r n ·) = qReparam k r n := by
  rw [Q, Q'_eq_of_bijective (toGaps_bijective k |>.comp (change k).bijective)]
  simp_rw [sum_sum_type, sum_add_distrib, Function.comp_apply,
    reindex_apply_inl, reindex_apply_inr, qMatrix_inr_inl_eq_zero,
    zero_mul, sum_const_zero, zero_add,
    qMatrix_apply, val_toGaps_change_inr_sub_val_toGaps_change_inr,
    int_val_toGaps_change_inr, qReparam]
  rw [add_right_comm]

/-- A more convenient form of `lhsReparam`. -/
theorem lhsReparam_eq :
    lhsReparam k r n =
    X ^ (qReparam k r n).toNat *
    (∏ i : Fin k, qChoose X
      (if h : i.val + 1 < k then n ⟨k + i + 1, by omega⟩ else r ⟨k - 1, by omega⟩)
      (n ⟨k + i, by omega⟩)) *
    (∏ i : Fin k, extendedQChoose X
      (r ⟨k - 1 - i, by omega⟩ - if i.val = 0 then 0 else n ⟨i - 1, by omega⟩)
      (n ⟨i, by omega⟩ - if i.val = 0 then 0 else n ⟨i - 1, by omega⟩)) := by
  unfold lhsReparam lhsTermInner
  simp_rw [prod_range, Q'_eq_Q, Q_reindex_eq_qReparam,
    ← reindex_apply_inl r n, ← reindex_apply_inr r n, extendNat_subtype (reindex k r n),
    ← apply_dite]
  congr! 5
  · grind
  · grind
  · grind
  · split_ifs with h
    · simp [h]
    · grind
  · grind
  · split_ifs with h
    · simp [h]
    · grind

/-- A more convenient form of `lhsReparam`. -/
theorem lhsReparam_succ (k : ℕ) (r : Fin (k + 1) → ℕ) (n : Fin (2 * (k + 1)) → ℕ) :
    lhsReparam (k + 1) r n =
    X ^ (qReparam (k + 1) r n).toNat *
    (∏ i : Fin k, qChoose X (n ⟨k + i + 2, by omega⟩) (n ⟨k + i + 1, by omega⟩)) *
    qChoose X (r (.last k)) (n ⟨2 * k + 1, by omega⟩) *
    qChoose X (r (.last k)) (n 0) *
    ∏ i : Fin k, extendedQChoose X
      (r ⟨k - 1 - i, by omega⟩ - n ⟨i, by omega⟩)
      (n ⟨i + 1, by omega⟩ - n ⟨i, by omega⟩) := by
  rw [lhsReparam_eq, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  simp [mul_assoc]
  grind

end lhs_term

section rhs_term

theorem rhsTerm_succ (k : ℕ) (r m : Fin (k + 1) → ℕ) :
    rhsTerm (k + 1) r m =
      X ^ (∑ i : Fin (k + 1), (r i ^ 2 + m i ^ 2 - r i * m i)) *
      (∏ i : Fin k, qChoose X (r i.castSucc - r i.succ + m i.succ) (m i.castSucc)) *
      qChoose X (2 * r (.last k)) (m (.last k)) := by
  rw [rhsTerm, Fin.prod_univ_castSucc, mul_assoc]
  grind

theorem support_rhsTerm_of_antitone (k : ℕ) [NeZero k]
    (r : Fin k → ℕ) (hr : Antitone r := by simp_all) :
    (rhsTerm k r).support ⊆
    (piFinset fun _ ↦ range (2 * r 0 + 1) : Finset (Fin k → ℕ)) := fun m hm ↦ by
  obtain _ | k := k
  · rename_i h
    simp only [neZero_zero_iff_false] at h
  simp_rw [Function.mem_support, rhsTerm_succ,
    mul_ne_zero_iff, prod_ne_zero_iff, qChoose_X_ne_zero_iff, mem_univ, true_imp_iff] at hm
  simp only [two_mul, coe_piFinset, coe_range, Set.mem_pi, Set.mem_univ, Set.mem_Iio,
    Order.lt_add_one_iff, forall_const]
  intro i
  trans r i + r (.last k)
  · refine Fin.reverseInduction (by grind) (fun i ih ↦ ?_) i
    grw [hm.1.2, ih, ← add_assoc, Nat.sub_add_cancel (hr <| by grind)]
  · exact add_le_add (hr (by grind)) (hr (by grind))

end rhs_term

end ThreeOne

end HJO.SumToSum

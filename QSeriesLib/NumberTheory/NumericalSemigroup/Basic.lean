module

import QSeriesLib.Data.Int.ModEq
import QSeriesLib.Data.Nat.ModEq
public import QSeriesLib.NumberTheory.CoarseFrobeniusNumber
public import QSeriesLib.NumberTheory.NatAddSubmonoidClosure
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
public meta import Mathlib.Tactic.ToAdditive
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Basic theory of numerical semigroups
-/

@[expose] public section

open Finset AddSubmonoid CoarseFrobenius

/-- Tactic for discharging `gcd = 1` goals. -/
macro "gcd_tac" : tactic =>
  `(tactic| first | rfl | assumption | simp_all [gcd_eq_nat_gcd]; try grind)

theorem AddSubmonoid.mem_closure_pair_nat_iff {a b j n : ℕ} (hab : a.Coprime b := by gcd_tac)
    (hja : j < a) (hmod : n % a = (j * b) % a) :
    n ∈ AddSubmonoid.closure {a, b} ↔ j * b ≤ n := by
  simpa [mem_closure_pair] using Nat.exists_mul_add_mul_eq_iff_mul_le_of_coprime hab hja hmod

/-- A numerical semigroup is an additive submonoid of `ℕ` with a finite set of gaps. -/
structure NumericalSemigroup : Type extends AddSubmonoid ℕ where
  /-- The gaps of a numerical semigroup. -/
  gaps : Finset ℕ
  mem_gaps_iff' {n} : n ∈ gaps ↔ n ∉ toAddSubmonoid

namespace NumericalSemigroup

attribute [coe] toAddSubmonoid

theorem toAddSubmonoid_injective : Function.Injective toAddSubmonoid
  | ⟨s, _, _⟩, ⟨t, _, _⟩, h => by congr; grind

instance : SetLike NumericalSemigroup ℕ where
  coe s := s.carrier
  coe_injective _ _ h := toAddSubmonoid_injective <| SetLike.coe_injective h

instance : PartialOrder NumericalSemigroup := .ofSetLike _ _

@[simp] theorem mem_mk_iff (s g h n) : n ∈ mk s g h ↔ n ∈ s := Iff.rfl

theorem mem_gaps_iff (s : NumericalSemigroup) {n} : n ∈ s.gaps ↔ n ∉ s := s.mem_gaps_iff'

@[simp] theorem mem_toAddSubmonoid_iff (s : NumericalSemigroup) {n} :
    n ∈ s.toAddSubmonoid ↔ n ∈ s := Iff.rfl

@[simp] theorem zero_notMem_gaps (s : NumericalSemigroup) : 0 ∉ s.gaps := by
  simp [mem_gaps_iff, ← mem_toAddSubmonoid_iff]

@[ext] theorem ext {s₁ s₂ : NumericalSemigroup} (ih : ∀ n, n ∈ s₁ ↔ n ∈ s₂) : s₁ = s₂ :=
  toAddSubmonoid_injective <| SetLike.ext ih

instance : OrderTop NumericalSemigroup where
  top :=
  { toAddSubmonoid := ⊤
    gaps := ∅
    mem_gaps_iff' := by simp }
  le_top s _ _ := trivial

@[simp] theorem mem_top (n) : n ∈ (⊤ : NumericalSemigroup) := trivial
@[simp] theorem gaps_top : (⊤ : NumericalSemigroup).gaps = ∅ := rfl
theorem notMem_gaps_top (n) : n ∉ (⊤ : NumericalSemigroup).gaps := notMem_empty _

theorem sub_mem_gaps_of_mem
    {s : NumericalSemigroup} {m n : ℕ} (hm : m ∈ s.gaps) (hn : n ∈ s) (hmn : n ≤ m) :
    m - n ∈ s.gaps := by
  obtain ⟨m, rfl⟩ := exists_add_of_le hmn
  rw [mem_gaps_iff] at hm ⊢
  rw [Nat.add_sub_cancel_left]
  exact fun hms ↦ hm <| s.add_mem hn hms

/-- Construct a numerical semigroup from a finite set of generators.

If the `gcd` of the generators is not `1`, then we use the junk value `⊤`. -/
def finspan (d : Finset ℕ) : NumericalSemigroup where
  __ := if d.gcd id = 1 then AddSubmonoid.closure d else ⊤
  -- `sortR` is used instead of `sort` because it is kernel-reducible
  gaps := if d.gcd id = 1 then
      {g ∈ range (reduceList d.sortR) | g ∉ AddSubmonoid.closure (d : Set ℕ)}
    else ∅
  mem_gaps_iff' := by
    split_ifs <;> simp +contextual [← not_le, -Nat.not_le, not_imp_not,
      Nat.mem_addSubmonoidClosure_finset_of_reduceList_sort_le, *]

theorem mem_finspan_of_mem
    {s : Finset ℕ} {i : ℕ} (his : i ∈ s) (hs : s.gcd id = 1 := by gcd_tac) :
    i ∈ finspan s := by simpa [finspan, hs] using AddSubmonoid.subset_closure his

example : (finspan {3, 4}).gaps = {1, 2, 5} := rfl
example : (finspan {3, 6}).gaps = ∅ := rfl

@[simp] theorem mem_finspan_iff (d : Finset ℕ) (hd : d.gcd id = 1 := by gcd_tac) (n) :
    n ∈ finspan d ↔ n ∈ AddSubmonoid.closure (d : Set ℕ) := by simp [finspan, hd]

@[simp] theorem finspan_insert_zero (d : Finset ℕ) :
    finspan (insert 0 d) = finspan d := by
  ext; simp [finspan]

theorem finspan_insert_one (d : Finset ℕ) :
    finspan (insert 1 d) = ⊤ := by
  ext; simp [finspan, ← Set.union_singleton, closure_union]

@[simp] theorem gaps_insert_one (d : Finset ℕ) :
    (finspan (insert 1 d)).gaps = ∅ := by
  rw [finspan_insert_one, gaps_top]

theorem finspan_pair_mul (a b : ℕ) : finspan {a, a * b} = ⊤ := by
  by_cases h : a = 1
  · simp [finspan_insert_one, h]
  ext
  simp [finspan, gcd_eq_nat_gcd, h]

@[simp] theorem gaps_pair_mul (a b : ℕ) :
    (finspan {a, a * b}).gaps = ∅ := by
  rw [finspan_pair_mul, gaps_top]

@[simp] theorem finspan_singleton (a : ℕ) : finspan {a} = ⊤ := by
  ext
  simp [finspan]
  split_ifs <;> simp [*]

theorem gaps_pair_eq {a b : ℕ} (hab : a.Coprime b := by gcd_tac) :
    (finspan {a, b}).gaps =
      (range a).biUnion fun j ↦ (range (j * b / a)).image (a * · + (j * b) % a) := by
  ext n
  obtain rfl | ha0 := eq_or_ne a 0
  · simp
  obtain ⟨j, hja, hmod⟩ := Nat.exists_mul_mod_eq_of_coprime n hab.symm ha0
  rw [mul_comm] at hmod
  simp only [mem_gaps_iff, mem_finspan_iff (d := {a, b}), coe_insert, coe_singleton,
    mem_closure_pair_nat_iff hab hja hmod.symm, not_le, mem_biUnion, mem_range, mem_image]
  constructor
  · -- n < j * b → exists witness (i = n / a)
    intro hlt
    refine ⟨j, hja, n / a, ?_, ?_⟩
    · rwa [Nat.div_lt_div_iff_of_modEq hmod.symm]
    · rw [hmod, Nat.div_add_mod]
  · -- witness → n < j * b
    rintro ⟨j', hj'a, i, hi, rfl⟩
    rw [Nat.mul_add_mod, Nat.mod_mod] at hmod
    have hjj' : j % a = j' % a := Nat.ModEq.cancel_right_of_coprime hab hmod
    rw [Nat.mod_eq_of_lt hj'a, Nat.mod_eq_of_lt hja] at hjj'; subst j'
    nlinarith [Nat.div_add_mod (j * b) a]

/-- For lemmas such as `finspan {3, 3 * k + 2}`. -/
theorem gaps_pair_mul_add_eq {a n b : ℕ} (hab : a.Coprime b := by gcd_tac) :
    (finspan {a, a * n + b}).gaps =
      (range a).biUnion fun j ↦ (range (j * n + j * b / a)).image (a * · + (j * b) % a) := by
  obtain rfl | ha0 := eq_zero_or_pos a
  · simp
  rw [gaps_pair_eq]
  congr! 4
  · rw [mul_add, mul_left_comm, Nat.mul_add_mod]
  · rw [mul_add, mul_left_comm, Nat.mul_add_div ha0]

theorem mem_gaps_pair_iff {a b : ℕ} (hab : a.Coprime b := by gcd_tac) {n} :
    n ∈ (finspan {a, b}).gaps ↔ ∃ j < a, ∃ i < j * b / a, a * i + j * b % a = n := by
  rw [gaps_pair_eq]
  simp

theorem card_gaps_pair_eq {a b : ℕ} (hab : a.Coprime b := by gcd_tac) :
    #(finspan {a, b}).gaps = ∑ j ∈ range a, j * b / a := by
  rw [gaps_pair_eq, card_biUnion]
  · congr! 1 with j hj
    rw [card_image_of_injective _ (by intro; aesop), card_range]
  · intro j₁ hj₁ j₂ hj₂ hne
    simp only [Function.onFun, disjoint_left, mem_image, SetLike.mem_coe, mem_range] at *
    refine fun x ⟨q₁, _, hx₁⟩ ⟨q₂, _, hx₂⟩ ↦ hne <| Nat.ModEq.eq_of_lt_of_lt
      (.cancel_right_of_coprime hab ?_) hj₁ hj₂
    rw [Nat.ModEq]
    convert congr($(hx₁.trans hx₂.symm) % a) using 1 <;> simp

theorem card_gaps_pair_mul_add_eq {a n b : ℕ} (hab : a.Coprime b := by gcd_tac) :
    #(finspan {a, a * n + b}).gaps = a.choose 2 * n + ∑ j ∈ range a, j * b / a := by
  obtain rfl | ha0 := eq_zero_or_pos a
  · simp
  rw [card_gaps_pair_eq]
  simp_rw [mul_add, mul_left_comm _ a, Nat.mul_add_div ha0, sum_add_distrib, ← sum_mul,
    sum_range_id, Nat.choose_two_right]

/-- Decide whether `n` is a gap of the numerical semigroup generated by `{a, b}`. -/
def memGapsPair? (a b n : ℕ) : Bool :=
  if a.gcd b = 1 then
    have j := (n * a.gcdB b % a).toNat
    n / a < j * b / a
  else false

theorem mem_gaps_pair_iff_memGapsPair? (a b n : ℕ) :
    n ∈ (finspan {a, b}).gaps ↔ memGapsPair? a b n := by
  unfold memGapsPair?
  split_ifs with hab
  · obtain rfl | ha0 := eq_zero_or_pos a
    · simp
    set j := (n * a.gcdB b % a).toNat
    have hj : n % a = (j * b) % a := Int.natCast_modEq_iff.mp <| by
      rw [Nat.cast_mul, Int.natCast_toNat_eq_self.mpr (Int.emod_nonneg _ <| by grind)]
      grw [Int.mod_modEq, mul_right_comm, mul_assoc, Int.gcd_b_modEq, hab]
      simp
    have hja : j < a := Int.toNat_lt' ha0 |>.mpr <| Int.emod_lt _ <| by grind
    rw [mem_gaps_iff, mem_finspan_iff {a, b}, coe_pair, mem_closure_pair_nat_iff hab hja hj]
    simp [Nat.div_lt_div_iff_of_modEq hj]
  · simp [finspan, *, gcd_eq_nat_gcd]

theorem mem_gaps_pair_of_memGapsPair? {a b n : ℕ} (h : memGapsPair? a b n = true := by rfl) :
    n ∈ (finspan {a, b}).gaps := by grind [mem_gaps_pair_iff_memGapsPair?]

theorem mem_gaps_pair_eq_true {a b n : ℕ} (h : memGapsPair? a b n = true := by rfl) :
    (n ∈ (finspan {a, b}).gaps) = True := by grind [mem_gaps_pair_iff_memGapsPair?]

theorem mem_gaps_pair_eq_false {a b n : ℕ} (h : memGapsPair? a b n = false := by rfl) :
    (n ∈ (finspan {a, b}).gaps) = False := by grind [mem_gaps_pair_iff_memGapsPair?]

variable (b k : ℕ)

theorem gaps_pair_two :
    (finspan {2, 2 * k + 1}).gaps = (range k).image (2 * · + 1) := by
  rw [gaps_pair_mul_add_eq]
  simp [range_add_one]

theorem gaps_pair_three_one :
    (finspan {3, 3 * k + 1}).gaps =
      (range k).image (3 * · + 1) ∪ (range (2 * k)).image (3 * · + 2) := by
  rw [gaps_pair_mul_add_eq, union_comm]
  simp [range_add_one]

theorem mem_gaps_pair_three_one_iff {k : ℕ} {n} :
    n ∈ (finspan {3, 3 * k + 1}).gaps ↔
    (∃ i < k, 3 * i + 1 = n) ∨ (∃ i < 2 * k, 3 * i + 2 = n) := by
  rw [gaps_pair_three_one]
  simp

theorem card_gaps_pair_three_one :
    #(finspan {3, 3 * k + 1}).gaps = 3 * k := by
  rw [card_gaps_pair_mul_add_eq]
  simp

theorem gaps_pair_three_two :
    (finspan {3, 3 * k + 2}).gaps =
      (range k).image (3 * · + 2) ∪ (range (2 * k + 1)).image (3 * · + 1) := by
  rw [gaps_pair_mul_add_eq, union_comm]
  simp [range_add_one]

theorem mem_gaps_pair_three_two_iff {k : ℕ} {n} :
    n ∈ (finspan {3, 3 * k + 2}).gaps ↔
    (∃ i < k, 3 * i + 2 = n) ∨ (∃ i < 2 * k + 1, 3 * i + 1 = n) := by
  rw [gaps_pair_three_two]
  simp

theorem card_gaps_pair_three_two :
    #(finspan {3, 3 * k + 2}).gaps = 3 * k + 1 := by
  rw [card_gaps_pair_mul_add_eq]
  simp [Finset.sum_range_succ]

namespace ThreeOne

/-- Enumerate the gaps of `(3, 3 * k + 1)` using `Fin (3 * k)` as index.

The first `k` indices map to `3 * i + 1` (gaps ≡ 1 mod 3),
the next `2 * k` indices map to `3 * (i - k) + 2` (gaps ≡ 2 mod 3). -/
@[grind] def toGaps (k : ℕ) (i : Fin (3 * k)) : (finspan {3, 3 * k + 1}).gaps :=
  ⟨if i < k then 3 * i + 1 else 3 * (i - k) + 2, by
    simp [mem_gaps_pair_three_one_iff]; split_ifs <;> grind⟩

theorem toGaps_bijective : (toGaps k).Bijective :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ h ↦ by grind, by
    rw [Fintype.card_coe, card_gaps_pair_three_one, Fintype.card_fin]⟩

/-- Inverse of `toGaps`: maps a gap element back to its `Fin (3 * k)` index. -/
@[grind] def ofGaps (k : ℕ) (j : (finspan {3, 3 * k + 1}).gaps) : Fin (3 * k) where
  val := if j.val % 3 = 1 then j / 3 else j / 3 + k
  isLt := by
    obtain ⟨i, rfl⟩ := toGaps_bijective k |>.surjective j
    grind

@[simp] theorem ofGaps_toGaps {k : ℕ} {i : Fin (3 * k)} :
    ofGaps k (toGaps k i) = i := by grind

@[simp] theorem toGaps_ofGaps {k : ℕ} {j : (finspan {3, 3 * k + 1}).gaps} :
    toGaps k (ofGaps k j) = j := by
  obtain ⟨i, rfl⟩ := toGaps_bijective k |>.surjective j
  rw [ofGaps_toGaps]

/-- Equivalence between `Fin (3 * k)` and the gaps of `(3, 3 * k + 1)`. -/
@[simps! apply symm_apply] def gapsEquiv (k : ℕ) :
    Fin (3 * k) ≃ (finspan {3, 3 * k + 1}).gaps where
  toFun := toGaps k
  invFun := ofGaps k
  left_inv _ := ofGaps_toGaps
  right_inv _ := toGaps_ofGaps

@[grind =] theorem val_toGaps_apply {k : ℕ} {i : Fin (3 * k)} :
    (toGaps k i).val = (if i < k then 3 * i + 1 else 3 * (i - k) + 2 : ℕ) := rfl

end ThreeOne

namespace ThreeTwo

/-- Enumerate the gaps of `(3, 3 * k + 2)` using `Fin (3 * k + 1)` as index.

The first `k` indices map to `3 * i + 2` (gaps ≡ 2 mod 3),
the next `2 * k + 1` indices map to `3 * (i - k) + 1` (gaps ≡ 1 mod 3). -/
@[grind] def toGaps (k : ℕ) (i : Fin (3 * k + 1)) : (finspan {3, 3 * k + 2}).gaps :=
  ⟨if h : i < k then 3 * i + 2 else 3 * (i - k) + 1, by
    simp [mem_gaps_pair_three_two_iff]; split_ifs <;> grind⟩

theorem toGaps_bijective : (toGaps k).Bijective :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ h ↦ by grind, by
    rw [Fintype.card_coe, card_gaps_pair_three_two, Fintype.card_fin]⟩

/-- Inverse of `toGaps`: maps a gap element back to its `Fin (3 * k + 1)` index. -/
@[grind] def ofGaps (k : ℕ) (j : (finspan {3, 3 * k + 2}).gaps) : Fin (3 * k + 1) where
  val := if j.val % 3 = 2 then j / 3 else j / 3 + k
  isLt := by
    obtain ⟨i, rfl⟩ := toGaps_bijective k |>.surjective j
    grind

@[simp] theorem ofGaps_toGaps {k : ℕ} {i : Fin (3 * k + 1)} :
    ofGaps k (toGaps k i) = i := by grind

@[simp] theorem toGaps_ofGaps {k : ℕ} {j : (finspan {3, 3 * k + 2}).gaps} :
    toGaps k (ofGaps k j) = j := by
  obtain ⟨i, rfl⟩ := toGaps_bijective k |>.surjective j
  rw [ofGaps_toGaps]

/-- Equivalence between `Fin (3 * k + 1)` and the gaps of `(3, 3 * k + 2)`. -/
@[simps! apply symm_apply] def gapsEquiv (k : ℕ) :
    Fin (3 * k + 1) ≃ (finspan {3, 3 * k + 2}).gaps where
  toFun := toGaps k
  invFun := ofGaps k
  left_inv _ := ofGaps_toGaps
  right_inv _ := toGaps_ofGaps

@[grind =] theorem val_toGaps_apply {k : ℕ} {i : Fin (3 * k + 1)} :
    (toGaps k i).val = (if i < k then 3 * i + 2 else 3 * (i - k) + 1 : ℕ) := rfl

end ThreeTwo

end NumericalSemigroup

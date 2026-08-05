module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # A coarse upper bound for the Frobenius number -/

@[expose] public section

namespace CoarseFrobenius

/-- `s` contains multiples of `d` starting from `d * i₀`. -/
@[grind] def ContainsMultiplesGE (s : AddSubmonoid ℕ) (d i₀ : ℕ) : Prop :=
  ∀ i ≥ i₀, d * i ∈ s

/-- The next `i₀` after adding `d₁` to the additive submonoid.

Note that the new `d` is `d.gcd d₁`. -/
def next (d i₀ d₁ : ℕ) : ℕ :=
  have g := d.gcd d₁
  (d / g) * i₀ + ((d / g) * (d₁ / g) + 1 - (d / g) - (d₁ / g))

/-- Auxiliary function for `reduceList`. -/
def reduceListAux (L : List ℕ) : ℕ × ℕ :=
  L.foldr (fun d₁ (d, i₀) ↦ (d.gcd d₁, next d i₀ d₁)) (0, 0)

/-- A coarse upper bound for the Frobenius number of a list. -/
def reduceList (L : List ℕ) : ℕ :=
  reduceListAux L |>.2

theorem reduceList_cons (d : ℕ) (L : List ℕ) :
    reduceList (d :: L) = next (L.foldr Nat.gcd 0) (reduceList L) d := by
  rw [reduceList, reduceList, reduceListAux, List.foldr_cons]
  dsimp
  congr 1
  clear d
  induction L with
  | nil => simp
  | cons d L ih => simpa [List.foldr_cons, ih] using Nat.gcd_comm ..

namespace ContainsMultiplesGE

@[simp] theorem zero_left (s : AddSubmonoid ℕ) (i : ℕ) : ContainsMultiplesGE s 0 i := by
  grind [zero_mem]

theorem mono {s₁ s₂ : AddSubmonoid ℕ} {d i : ℕ} (h₁ : ContainsMultiplesGE s₁ d i) (hs : s₁ ≤ s₂) :
    ContainsMultiplesGE s₂ d i := fun j hj ↦ hs <| h₁ j hj

@[simp]
theorem self (d i : ℕ) : ContainsMultiplesGE (AddSubmonoid.closure {d}) d i := fun j hj ↦ by
  rw [AddSubmonoid.mem_closure_singleton]
  exact ⟨j, mul_comm ..⟩

theorem pair {m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    ContainsMultiplesGE (AddSubmonoid.closure {m, n}) 1 (m * n + 1 - m - n) := fun i hi ↦ by
  obtain rfl | hm1 := eq_or_ne m 1
  · simpa [AddSubmonoid.mem_closure_pair] using ⟨i, 0, by simp⟩
  obtain rfl | hn1 := eq_or_ne n 1
  · simpa [AddSubmonoid.mem_closure_pair] using ⟨0, i, by simp⟩
  have hm2 : 2 ≤ m := by grind
  have hn2 : 2 ≤ n := by grind
  rw [← Nat.sub_add_eq, Nat.sub_add_comm (by nlinarith), Nat.sub_add_eq] at hi
  simpa using frobeniusNumber_iff.mp (frobeniusNumber_pair hmn (by grind) (by grind))
    |>.2 i (by nlinarith)

theorem mul_add_mem {s : AddSubmonoid ℕ} {d i₀ : ℕ} (h : ContainsMultiplesGE s d i₀) (i : ℕ) :
    d * (i₀ + i) ∈ s := h _ <| by grind

theorem next {s : AddSubmonoid ℕ} {d i₀ : ℕ} (h : ContainsMultiplesGE s d i₀) (d₁ : ℕ) :
    ContainsMultiplesGE (AddSubmonoid.closure {d₁} ⊔ s) (d.gcd d₁) (next d i₀ d₁) := by
  generalize hg : d.gcd d₁ = g
  obtain rfl | hd0 := eq_or_ne d 0
  · rw [Nat.gcd_zero_left] at hg; subst g
    exact (self _ _).mono (le_sup_left ..)
  obtain rfl | hd₁0 := eq_or_ne d₁ 0
  · rw [Nat.gcd_zero_right] at hg; subst g
    rw [AddSubmonoid.closure_singleton_zero, bot_sup_eq]
    simpa [CoarseFrobenius.next, Nat.div_self, pos_iff_ne_zero, hd0]
  intro i hi
  unfold CoarseFrobenius.next at hi
  dsimp at hi
  obtain ⟨d, d₁, hd, h₁, h₂⟩ := Nat.exists_coprime d d₁
  rw [hg] at *; subst h₁; subst h₂
  rw [mul_ne_zero_iff] at hd0 hd₁0
  rw [Nat.mul_div_cancel _ (by grind), Nat.mul_div_cancel _ (by grind)] at hi
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_assoc, mul_add]
  have := pair hd hd0.1 hd₁0.1 |>.mul_add_mem i
  rw [one_mul, AddSubmonoid.mem_closure_pair] at this
  obtain ⟨m, n, hmn⟩ := this
  simp_rw [AddSubmonoid.mem_sup, AddSubmonoid.mem_closure_singleton, ← hmn]
  exact ⟨_, ⟨n, rfl⟩, (d * g) * (i₀ + m), h.mul_add_mem _, by ring⟩

theorem ofList (L : List ℕ) :
    ContainsMultiplesGE (AddSubmonoid.closure {x | x ∈ L}) (L.foldr Nat.gcd 0) (reduceList L) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.mem_cons, Set.ofPred_or, Set.ofPred_eq_eq_singleton, List.foldr_cons,
      AddSubmonoid.closure_union, reduceList_cons]
    rw [Nat.gcd_comm]
    exact ih.next d

theorem ofFinset (s : Finset ℕ) :
    ContainsMultiplesGE (AddSubmonoid.closure s) (s.gcd id) (reduceList s.sort) := by
  convert ofList s.sort
  · ext; simp
  · rw [Finset.gcd, Finset.fold, Multiset.map_id, ← s.sort_eq (· ≤ ·), Multiset.coe_fold_r,
      funext₂ gcd_eq_nat_gcd]

end ContainsMultiplesGE

end CoarseFrobenius

theorem Nat.mem_addSubmonoidClosure_finset_of_reduceList_sort_le
    {s : Finset ℕ} (hs : s.gcd id = 1) {n : ℕ} (h : CoarseFrobenius.reduceList s.sort ≤ n) :
    n ∈ AddSubmonoid.closure s := by
  convert CoarseFrobenius.ContainsMultiplesGE.ofFinset s n h; grind

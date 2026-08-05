module

public import QSeriesLib.LinearAlgebra.QuadraticForm.Basis

/-! # Quadratic forms over ℤ -/

@[expose] public section

open Matrix Finset QuadraticMap QuadraticForm

section helper_lemmas

theorem Rat.exists_pi_int {n : Type*} [Finite n] (x : n → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : n → ℤ, (1 / d : ℚ) • (y · : n → ℚ) = x := by
  classical
  have := Fintype.ofFinite n
  let d := ∏ i : n, (x i).den
  have hd : d ≠ 0 := prod_ne_zero_iff.mpr (by grind [Rat.den_pos])
  refine ⟨d, by grind, fun i ↦ (d • x i).num, funext fun i ↦ ?_⟩
  have key : (d * x i).den = 1 := by
    unfold d
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num,
      ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  simp [Rat.coe_int_num_of_den_eq_one key, hd]

end helper_lemmas

namespace QuadraticMap

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem PosDefOn.piBaseChange_int_rat
    {Q : QuadraticForm ℤ (n → ℤ)} {S : Set (n → ℤ)} (hQ : Q.PosDefOn S)
    (T : Set (n → ℚ)) (hT : ∀ x ∈ T, ∃ c : ℚ, ∃ b ∈ S, c • (b · : n → ℚ) = x) :
    (Q.piBaseChange ℚ).PosDefOn T := by
  rintro x hxt hx0
  obtain ⟨c, b, hb, rfl⟩ := hT x hxt
  rw [QuadraticMap.map_smul, ← _root_.sq, piBaseChange_int_coe, smul_eq_mul]
  obtain ⟨hc0, hb0⟩ : c ≠ 0 ∧ b ≠ 0 := by simpa [funext_iff] using hx0
  positivity [hQ b hb hb0]

theorem PosDef.piBaseChange_int_rat
    {Q : QuadraticForm ℤ (n → ℤ)} (hQ : Q.PosDef) : (Q.piBaseChange ℚ).PosDef := by
  rw [← posDefOn_univ] at hQ ⊢
  exact hQ.piBaseChange_int_rat .univ fun x _ ↦ let ⟨d, hd, y, hdy⟩ := Rat.exists_pi_int x
    ⟨_, _, trivial, hdy⟩

end QuadraticMap

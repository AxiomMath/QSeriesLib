module

public import Mathlib.Data.Nat.ModEq

/-! # Modular equivalence on `ℕ`
-/

@[expose] public section

variable {a b j n : ℕ}

theorem Nat.div_lt_div_iff_of_modEq {a b n : ℕ} (h : a ≡ b [MOD n]) :
    a / n < b / n ↔ a < b := by
  obtain rfl | hn0 := eq_zero_or_pos n
  · simp_all
  nth_rw 2 [← Nat.div_add_mod a n, ← Nat.div_add_mod b n]
  rw [h, Nat.add_lt_add_iff_right, Nat.mul_lt_mul_left hn0]

/-- The first representable number by `(a, b)` in residue class `jb mod a` is `jb`. -/
theorem Nat.exists_mul_add_mul_eq_iff_mul_le_of_coprime (hab : a.Coprime b)
    (hja : j < a) (hmod : n % a = (j * b) % a) :
    (∃ x y : ℕ, x * a + y * b = n) ↔ j * b ≤ n := by
  constructor
  · -- representable → bound: y ≡ j (mod a), so y ≥ j, so n ≥ jb
    rintro ⟨x, y, rfl⟩
    rw [Nat.mul_add_mod'] at hmod
    replace hmod : y % a = j % a := Nat.ModEq.cancel_right_of_coprime hab hmod
    grw [← Nat.mod_eq_of_lt hja, ← hmod, Nat.mod_le, ← Nat.le_add_left]
  · -- bound → representable: n - jb ≡ 0 (mod a), so n = ka + jb
    intro hge
    have hdvd := (Nat.modEq_iff_dvd' hge).mp hmod.symm
    exact ⟨(n - j * b) / a, j, by rw [Nat.div_mul_cancel hdvd]; omega⟩

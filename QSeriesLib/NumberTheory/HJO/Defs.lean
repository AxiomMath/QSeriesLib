module

public import QSeriesLib.LinearAlgebra.QuadraticForm.Basic
public import QSeriesLib.NumberTheory.NumericalSemigroup.Basic
public import QSeriesLib.NumberTheory.QTheory.Defs
public import QSeriesLib.RingTheory.LaurentSeriesRedo.Basic
public import QSeriesLib.RingTheory.PowerSeries.DiscreteTopology

/-! # The statement of the HJO conjecture

Since we do not currently know that `Q` is positive, we state the conjecture in Laurent series,
which is `HJO.Conjecture`.

But **assuming `Q` is positive**, we can state the conjecture in `ℤ⟦X⟧`, which is `HJO.Conjecture'`.

Their equivalence **when** `Q` is in fact positive is proved in
`QSeriesLib/NumberTheory/HJO/OfPosDef.lean`.

## Naming Convention

There are objects specialised to `G = (finspan {a, b}).gaps`. The specialised versions will have
a normal name (e.g. `Q`), while the general version will have a primed name (e.g. `Q'`).

The general version is sometimes useful for proving.
-/

@[expose] public section

open Finset PowerSeries DiscreteTopology NumericalSemigroup
open scoped QTheory

namespace HJO
variable (G : Finset ℕ) (a b : ℕ) (n : ℤ)

/-- Make a function `G → ℤ` total by extending it by value `0`. -/
def extend {G : Finset ℕ} (n : G → ℤ) (i : ℕ) : ℤ := if h : i ∈ G then n ⟨i, h⟩ else 0

/-- Make a function `G → ℕ` total by extending it by value `0`. -/
def extendNat {G : Finset ℕ} (n : G → ℕ) (i : ℕ) : ℕ := if h : i ∈ G then n ⟨i, h⟩ else 0

/-- The function `U` used in the HJO conjecture. -/
def U (a b : ℕ) (n : ℤ) : ℤ :=
  (if 0 ≤ n then 1 else 0) - (if a ≤ n then 1 else 0) - (if b ≤ n then 1 else 0) +
    (if a + b ≤ n then 1 else 0)

/-- A faster version of `U`. -/
def uFast (a b : ℕ) (n : ℤ) : ℤ :=
  if 0 ≤ n then if min a b ≤ n then if max a b ≤ n then if a + b ≤ n then
    0 else -1 else 0 else 1 else 0

theorem uFast_eq_U : uFast = U := by
  ext a b n
  unfold U uFast
  grind

/-- The matrix of the quadratic form `HJO.Q` used in the HJO conjecture. -/
def qMatrix : Matrix G G ℤ := .of fun i j ↦ U a b (↑j - ↑i)

/-- The quadratic form used in the HJO conjecture, unspecialised version (see `Q`). -/
def Q' : QuadraticForm ℤ (G → ℤ) := (qMatrix G a b).toQuadraticForm

/-- The quadratic form used in the HJO conjecture. -/
def Q : QuadraticForm ℤ ((finspan {a, b}).gaps → ℤ) := Q' (finspan {a, b}).gaps a b

@[simp] theorem Q'_eq_Q (a b : ℕ) : Q' (finspan {a, b}).gaps a b = Q a b := rfl

/-- An extension of the q-Pochhammer symbol to negative integers, used in the HJO conjecture. -/
noncomputable def extendedSelfQPochhammer (n : ℤ) : ℤ⟦X⟧ :=
  if 0 ≤ n then (X; X)_n.toNat else 0

/-- An extension of the inverse q-Pochhammer symbol to negative integers, used in the HJO
conjecture. -/
noncomputable def extendedSelfQPochhammerInv (n : ℤ) : ℤ⟦X⟧ :=
  if 0 ≤ n then invOfUnit (X; X)_n.toNat 1 else 0

/-- The multiplicand in the left hand side of the HJO conjecture. -/
noncomputable def multiplicand (n : G → ℤ) (i : G) : ℤ⟦X⟧ :=
  extendedSelfQPochhammer (n i - extend n (i.val - (a + b))) *
  extendedSelfQPochhammerInv (n i - extend n (i.val - a)) *
  extendedSelfQPochhammerInv (n i - extend n (i.val - b))

/-- The left hand side of the HJO conjecture, notated `Z_\inf` in literature,
unspecialised version (see `Z`). -/
noncomputable def Z' : LaurentSeries₁ ℤ :=
  ∑' n : G → ℤ, (∏ i : G, multiplicand G a b n i) * .xPow (Q' G a b n)

/-- The left hand side of the HJO conjecture, notated `Z_\inf` in literature. -/
noncomputable def Z : LaurentSeries₁ ℤ := Z' (finspan {a, b}).gaps a b

/-- The left hand side of the HJO conjecture, notated `Z_\inf` in literature,
**assuming `Q` is positive**, unspecialised version (see `zNat`). -/
noncomputable def zNat' : ℤ⟦X⟧ :=
  ∑' n : G → ℤ, (∏ i : G, multiplicand G a b n i) * X ^ (Q' G a b n).toNat

/-- The left hand side of the HJO conjecture, notated `Z_\inf` in literature,
**assuming `Q` is positive**. -/
noncomputable def zNat : ℤ⟦X⟧ := zNat' (finspan {a, b}).gaps a b

/-- The cone of support of the sum in `Z`. Unspecialised version (see `cone`). -/
def cone' (G : Finset ℕ) (a b : ℕ) : Set (G → ℤ) :=
  {n | (∀ i : G, 0 ≤ n i) ∧ (∀ i : G, ∀ h : i + a ∈ G, n i ≤ n ⟨_, h⟩) ∧
    (∀ i : G, ∀ h : i + b ∈ G, n i ≤ n ⟨_, h⟩)}

/-- The cone of support of the sum in `Z`. -/
def cone (a b : ℕ) : Set ((finspan {a, b}).gaps → ℤ) := cone' (finspan {a, b}).gaps a b

@[simp] theorem cone'_subset_Ici_zero (G : Finset ℕ) (a b : ℕ) : cone' G a b ⊆ Set.Ici 0 :=
  fun _n hn _i ↦ hn.1 _

/-- This is the negative of `r` in the literature. (`r` is always `≤ 0`.) -/
def negR (a b n : ℕ) : ℕ :=
  (min (min a b) (Int.bmod (a * n) (a + b)).natAbs) + (if (a + b) ∣ n then 1 else 0) - 1

example : (List.range 10 |>.map <| negR 3 4) = [0, 2, 0, 1, 1, 0, 2, 0, 2, 0] := rfl

/-- Junk value for 0 is correct. -/
theorem negR_zero (a b : ℕ) : negR a b 0 = 0 := by simp [negR]

/-- The right hand side of the HJO conjecture, notated `P` in literature. -/
noncomputable def charge : ℤ⟦X⟧ :=
  ∏' n : ℕ, invOfUnit (1 - X ^ n) 1 ^ negR a b n

/-- The HJO conjecture **assuming `Q` is positive**, which allows us to state it in `ℤ⟦X⟧`. -/
def Conjecture' (a b : ℕ) : Prop :=
  zNat a b = charge a b

/-- The HJO conjecture.

We currently don't know that `Q` is positive, so we have to state this in Laurent series.

`a.gcd b = 1` is not needed for the statement of the conjecture, but is implicitly assumed. -/
def Conjecture (a b : ℕ) : Prop :=
  Z a b = charge a b

end HJO

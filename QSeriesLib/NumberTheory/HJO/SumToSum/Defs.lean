module

public import QSeriesLib.NumberTheory.HJO.Defs

/-! # Sum-to-Sum Conjecture in HJO: Definitions

We state these conjectures in `ℕ[T;T⁻¹]` which can then be evaluated in any (semi)ring
(given a unit).

If we prove that the quadratic form is "positive", then we can upgrade it to `ℕ[X]`.
-/

@[expose] public section

open Finset Polynomial NumericalSemigroup

namespace HJO.SumToSum

/-- Extension of `qChoose` to integer arguments, returning `0` when either argument is negative. -/
def extendedQChoose {R : Type*} [CommSemiring R] (q : R) (n r : ℤ) : R :=
  if 0 ≤ n ∧ 0 ≤ r then qChoose q n.toNat r.toNat else 0

namespace ThreeOne

/-- The inner term in the summand of the LHS of `Conjecture`. -/
noncomputable def lhsTermInner
    (k : ℕ) (r : Fin k → ℕ) (G : Finset ℕ) (n : G → ℕ) : ℕ[X] :=
  X ^ (Q' G 3 (3 * k + 1) (n ·)).toNat *
  (∏ j ∈ range k, qChoose X (extendNat n (3 * j + 5)) (extendNat n (3 * j + 2))) *
  (∏ j : Fin k, extendedQChoose X
    (r (.rev j) - extendNat n (3 * j - 2))
    (extendNat n (3 * j + 1) - extendNat n (3 * j - 2)))

/-- The summand of the LHS of `Conjecture`. -/
noncomputable def lhsTerm
    (k : ℕ) (r : Fin k → ℕ) (G : Finset ℕ) (n : G → ℕ) : ℕ[X] :=
  if ∀ j : Fin k, extendNat (n ·) (6 * k - (3 * j + 1)) = r j then lhsTermInner k r G n else 0

/-- The summand of the RHS of `Conjecture`. -/
noncomputable def rhsTerm (k : ℕ) (r m : Fin k → ℕ) : ℕ[X] :=
  X ^ (∑ i : Fin k, (r i ^ 2 + m i ^ 2 - r i * m i)) *
  ∏ i : Fin k, if h : i.val + 1 = k then
    qChoose X (2 * r i) (m i)
    else qChoose X (r i - r ⟨i + 1, by omega⟩ + m ⟨i + 1, by omega⟩) (m i)

/-- Related to `HJO` for `(3, 3 * k + 1)`.

Differences with literature:
* Our `r` is 0-indexed.
* We combine the last two factors in LHS.
* We similarly combine RHS into one product.
-/
def Conjecture (k : ℕ) (r : Fin k → ℕ) : Prop :=
  ∑ᶠ m, lhsTerm k r (finspan {3, 3 * k + 1}).gaps m = ∑ᶠ m, rhsTerm k r m

end ThreeOne

end HJO.SumToSum

module

public import QSeriesLib.RingTheory.SymmetricFunction.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The shuffle identity, stated over the slope operators

`Challenge/Basic.lean` currently assumes the scalar recurrence the paper derives from BGLX
(3.7). That derivation also uses the paper's own multiplicativity result, so the hypothesis
is stronger than the literature supplies. This file builds the statement that is not.

The paper uses (3.7) only through its image under sign extraction `ε`, and that passage
rests on `ω` carrying a Schur function to its conjugate, together with the vanishing of a
Schur function at the one-letter alphabet off a single row — Macdonald, Chapter I, i.e.
literature. So the `ε`-image concedes nothing of the paper's own, which is the point of
stating it.

After `ε` the identity is scalar:

    (-1)^{N(b+1)} · ε (Θ (C_α 1) 1) = ∑_P q^{h(P)} u^{area(P)}

summed over the paths whose diagonal returns follow the composition `α`. `Θ` enters only
through `IsSlopeHom`, so no construction of it is assumed: if no slope homomorphism
existed the statement would be vacuous and yield nothing, which is the safe direction,
and BGLX prove one exists.

Paths are height vectors rather than functions `ℕ → ℕ`, so that they form a `Fintype` and
the right-hand side is an honest `Finset` sum.
-/

@[expose] public section

open Finset

namespace RationalShuffle

/-- A path in the `aN × bN` rectangle as a height vector: `y r` is the height reached after
all north steps at horizontal coordinate `r`. -/
abbrev Heights (a b N : ℕ) := Fin (a * N + 1) → Fin (b * N + 1)

variable {a b N : ℕ}

/-- The height at an arbitrary index, clamped outside the rectangle: `0` below and `bN`
above, matching the convention that the path starts on the diagonal and ends at the top. -/
def ht (y : Heights a b N) (r : ℕ) : ℕ :=
  if h : r < a * N + 1 then (y ⟨r, h⟩ : ℕ) else b * N

/-- A below-diagonal path: starts on the diagonal, weakly increasing, never above the
diagonal. Decidable, and stated with the adjacent monotonicity condition — equivalent to
monotonicity, and finitely checkable, so the path family below is a genuine `Finset`. -/
def IsPath (y : Heights a b N) : Bool :=
  decide (ht y 0 = 0) &&
    ((List.range (a * N)).all fun r => decide (ht y r ≤ ht y (r + 1))) &&
    ((List.range (a * N + 1)).all fun r => decide (a * ht y r ≤ b * r))

/-- `A i`, the first horizontal coordinate at which the path reaches height `i`. Total:
falls back to `aN` when the height is never reached. -/
def firstReach (y : Heights a b N) (i : ℕ) : ℕ :=
  (((List.range (a * N + 1)).find? fun r => decide (i ≤ ht y r))).getD (a * N)

/-- The arm of the cell `(r, i)`: how far right of the path's first arrival at height `i`
the cell sits. -/
def arm (y : Heights a b N) (r i : ℕ) : ℕ := r - firstReach y i

/-- The leg of the cell `(r, i)`: how far below the path's height at `r` the cell sits. -/
def leg (y : Heights a b N) (r i : ℕ) : ℕ := ht y r - i

/-- The hook count of the paper's eq:hook, on the bottom-right diagram: the cells whose
arm and leg satisfy `b·arm ≤ a(leg+1)` and `a·leg < b(arm+1)`. The first inequality is weak
and the second strict — the noncoprime convention of BGLX Algorithm 6.1(3), under which the
two endpoints may not be interchanged. -/
def hookCount (y : Heights a b N) : ℕ :=
  ((univ : Finset (Fin (a * N + 1) × Fin (b * N + 1))).filter fun c =>
    1 ≤ (c.1 : ℕ) ∧ (c.1 : ℕ) < a * N ∧ 1 ≤ (c.2 : ℕ) ∧ (c.2 : ℕ) ≤ ht y c.1 ∧
      b * arm y c.1 c.2 ≤ a * (leg y c.1 c.2 + 1) ∧
      a * leg y c.1 c.2 < b * (arm y c.1 c.2 + 1)).card

/-- `area(P) = ∑_{r=1}^{aN-1} (⌊b r / a⌋ - y_r)`, the full lattice squares between the path
and the diagonal. -/
def pathArea (y : Heights a b N) : ℕ := ∑ r ∈ Ico 1 (a * N), (b * r / a - ht y r)

/-- The path's diagonal returns follow the composition `α`: it passes through `(a s, b s)`
for every partial sum `s` of `α`. -/
def HasReturns (α : List ℕ) (y : Heights a b N) : Bool :=
  (α.scanl (· + ·) 0).all fun s => decide (ht y (a * s) = b * s)

section Statement

open SymmetricFunction

variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]

/-- **BGLX (3.7) after sign extraction.** For every slope homomorphism `Θ` at `(a, b)` and
every composition `α` of `N`,

    (-1)^{N(b+1)} · ε (Θ (C_α 1) 1) = ∑_P q^{h(P)} u^{area(P)},

summed over the below-diagonal paths in the `aN × bN` rectangle whose diagonal returns
follow `α`.

`Θ` is quantified over rather than constructed, so this assumes nothing about the `U_k`
freely generating `Λ`. The `ε`-image is used because that is the form the argument
consumes, and the passage from (3.7) to it is Macdonald's — literature. -/
def ShuffleEpsilon (a b : ℕ) (q u : F) : Prop :=
  ∀ (Θ : Lambda F →ₐ[F] Module.End F (Lambda F)), IsSlopeHom a b q u Θ →
    ∀ α : List ℕ, (∀ r ∈ α, 0 < r) →
      (-1 : F) ^ (α.sum * (b + 1)) * epsilon (Θ (CopComp q α 1) 1) =
        ∑ y ∈ (univ : Finset (Heights a b α.sum)).filter
            (fun y => IsPath y && HasReturns α y),
          q ^ hookCount y * u ^ pathArea y

end Statement

end RationalShuffle

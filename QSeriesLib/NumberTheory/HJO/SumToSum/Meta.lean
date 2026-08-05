module

public import QSeriesLib.NumberTheory.HJO.SumToSum.Basic -- shake: keep
import QSeriesLib.NumberTheory.NumericalSemigroup.Meta
public import QSeriesLib.Util.Qq

/-! # Meta machinery for sum-to-sum identities
-/

@[expose] public section

open Lean Meta Qq NumericalSemigroup

namespace HJO.SumToSum.ThreeOne

/-- A simproc to reduce `reindex k r n j` for concrete values of `k` and `j`. -/
dsimproc ↓ reduce_reindex (reindex _ _ _ _) := fun e ↦ do
  let ⟨1, ~q(ℕ), ~q(reindex $kE $r $n ⟨$jE, _⟩)⟩ ← inferTypeQ e | return .continue
  let some k ← (evalNat kE).run | return .continue
  let some j := jE.nat? | return .continue
  have i := if j % 3 = 1 then j / 3 else j / 3 + k
  if i < 2 * k then
    let iE ← mkOfNatQ q(Fin (2 * $kE)) i
    return .done q($n $iE)
  else
    let iE ← mkOfNatQ q(Fin $kE) (3 * k - (i + 1))
    return .done q($r $iE)

example (n₁ n₂ n₄ n₅ r₁ r₂ : ℕ) :
    reindex 2 ![r₁, r₂] ![n₁, n₄, n₂, n₅] g%1 = n₁ := by
  simp only [↓reduce_reindex]
  guard_target = ![n₁, n₄, n₂, n₅] 0 = n₁
  rfl

example (n₁ n₂ n₄ n₅ r₁ r₂ : ℕ) :
    reindex 2 ![r₁, r₂] ![n₁, n₄, n₂, n₅] g%2 = n₂ := by
  simp only [↓reduce_reindex]
  guard_target = ![n₁, n₄, n₂, n₅] 2 = n₂
  rfl

example (n₁ n₂ n₄ n₅ r₁ r₂ : ℕ) :
    reindex 2 ![r₁, r₂] ![n₁, n₄, n₂, n₅] g%8 = r₂ := by
  simp only [↓reduce_reindex]
  guard_target = ![r₁, r₂] 1 = r₂
  rfl

/-- Simproc to reduce `bound k r i` for concrete values of `k`, and `i`. -/
dsimproc ↓ reduce_bound (bound _ _ _) := fun e ↦ do
  let ⟨1, ~q(ℕ), ~q(bound $kE $r $iE)⟩ ← inferTypeQ e | return .continue
  let some k ← (evalNat kE).run | return .continue
  let some i := iE.nat? | return .continue
  have i' := if i < k then k - (i + 1) else k - 1
  let iE' ← mkOfNatQ q(Fin $kE) i'
  return .done q($r $iE')

example (r₁ r₂ r₃ : ℕ) : bound 3 ![r₁, r₂, r₃] 0 = r₃ := by
  simp only [↓reduce_bound]
  simp

end HJO.SumToSum.ThreeOne

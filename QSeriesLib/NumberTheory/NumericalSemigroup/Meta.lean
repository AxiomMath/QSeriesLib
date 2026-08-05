module

public meta import QSeriesLib.NumberTheory.NumericalSemigroup.Basic
import QSeriesLib.NumberTheory.NumericalSemigroup.Basic
public import QSeriesLib.Util.Qq
import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.SetLike.Basic
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

/-! # Meta utilities for numerical semigroups
-/

@[expose] public section

open Lean Meta Elab Term PrettyPrinter.Delaborator SubExpr Qq

namespace NumericalSemigroup

section tactics

/-- Build the expression `⟨n, by decide⟩ : (finspan {a, b}).gaps`. -/
meta def mkGapsPairLitQ (aE bE : Q(ℕ)) (n : ℕ) : Q((finspan {$aE, $bE}).gaps) :=
  have nE := mkNatLitQ n
  have pf : Q(memGapsPair? $aE $bE $nE = true) := reflBoolTrue
  q(⟨$nE, mem_gaps_pair_of_memGapsPair? $pf⟩)

/-- Allow one to write `n : (finspan {a, b}).gaps` instead of `⟨n, by decide⟩`. -/
scoped elab:max (name := gapsLit) "g%" n:num : term <= typ => do
  -- inferTypeQ doesn't work because the level can be `?u + 1`, I don't know why
  have typ : Q(Type) := typ
  let ~q(↥(finspan {$aE, $bE}).gaps) := typ | throwUnsupportedSyntax
  let some a ← (evalNat aE).run | throwUnsupportedSyntax
  let some b ← (evalNat bE).run | throwUnsupportedSyntax
  have n := n.getNat
  if !memGapsPair? a b n then throwUnsupportedSyntax
  return mkGapsPairLitQ aE bE n

-- TODO: debug why the following doesn't work:
-- #check fun n : (finspan {3, 3 * 2 + 1}).gaps → ℕ ↦ n (g%5)

/-- info: ⟨17, ⋯⟩ : ↥(finspan {3, 2 * 5 + 0}).gaps -/
#guard_msgs in
#check (g%17 : (finspan {3, 2 * 5 + 0}).gaps)

/-- info: n ⟨5, ⋯⟩ : ℕ -/
#guard_msgs in
variable (n : (finspan {3, 3 * 2 + 1}).gaps → ℕ) in
#check n g%5

/-- info: have this := Fin.cons ⟨1, ⋯⟩ (Fin.cons ⟨2, ⋯⟩ Fin.elim0);
this : Fin 2 → ↥(finspan {3, 4}).gaps -/
#guard_msgs in
#check show Fin 2 → (finspan {3, 4}).gaps from Fin.cons g%1 (Fin.cons g%2 Fin.elim0)

/-- Delaborate `⟨17, by deicde⟩` to just `17` for elements of gap. -/
@[scoped app_delab Subtype.mk] meta def delabGapsLit : Delab := do
  let ⟨1, ~q((finspan {$aE, $bE}).gaps), ~q(⟨$nE, $pf⟩)⟩ ← inferTypeQ (← getExpr)
    | failure
  let some n := nE.nat? | failure
  return Syntax.mkNatLit n

/-- info: 17 : ↥(finspan {3, 10}).gaps -/
#guard_msgs in
#check (g%17 : (finspan {3, 10}).gaps)

/-- Simproc to reduce `n ∈ (finspan {a, b}).gaps` for concrete values of `a` and `b`. -/
simproc ↓ reduce_mem_gaps_finspan_pair (Membership.mem _ _) := fun e ↦ do
  let ⟨1, .sort 0, ~q($nE ∈ (finspan {$aE, $bE}).gaps)⟩ ← inferTypeQ e | return .continue
  let (some n, some a, some b) := (nE.nat?, aE.nat?, bE.nat?) | return .continue
  have res := memGapsPair? a b n
  have pf := if res then mkApp4 (mkConst ``mem_gaps_pair_eq_true) aE bE nE reflBoolTrue
    else mkApp4 (mkConst ``mem_gaps_pair_eq_false) aE bE nE reflBoolFalse
  return .done
    { expr := mkPropLitQ res
      proof? := pf }

example : 17 ∈ (finspan {3, 10}).gaps := by simp only [↓reduce_mem_gaps_finspan_pair]
example : 18 ∉ (finspan {3, 10}).gaps := by
  simp only [↓reduce_mem_gaps_finspan_pair, not_false_eq_true]

namespace ThreeOne

/-- A simproc to reduce `toGaps k i` for concrete values of `k` and `i`. -/
dsimproc ↓ reduce_toGaps (toGaps _ _) := fun e ↦ do
  let ⟨1, ~q((finspan {3, 3 * $kE + 1}).gaps), ~q(toGaps _ $iE)⟩ ← inferTypeQ e | return .continue
  let some k ← (evalNat kE).run | return .continue
  let some i := iE.nat? | return .continue
  have j := if i < k then 3 * i + 1 else 3 * (i - k) + 2
  return .done <| mkGapsPairLitQ q(3) q(3 * $kE + 1) j

example : toGaps 1 2 = g%5 := by simp only [↓reduce_toGaps]

/-- Simproc to reduce `ofGaps k ⟨j, _⟩` for concrete `k` and `j`. -/
dsimproc ↓ reduce_ofGaps (ofGaps _ _) := fun e ↦ do
  let ⟨1, ~q(Fin (3 * $kE)), ~q(ofGaps _ ⟨$jE, _⟩)⟩ ← inferTypeQ e | return .continue
  let some k ← (evalNat kE).run | return .continue
  let some j ← (evalNat jE).run | return .continue
  have i := if j % 3 = 1 then j / 3 else j / 3 + k
  let iE ← mkOfNatQ q(Fin (3 * $kE)) i
  return .done iE

example : ofGaps 1 g%5 = 2 := by simp only [↓reduce_ofGaps]

end ThreeOne

end tactics

end NumericalSemigroup

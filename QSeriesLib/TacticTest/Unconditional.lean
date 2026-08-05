module

public import QSeriesLib.Util.Unconditional
import Batteries.Tactic.Lint.Basic

/-! # Tests for `declare_unconditional_syntax`
-/

@[expose] public section

namespace Test

/-- Test function. -/
def fakeHypergeometric (r s : Nat) : Nat := r + s

declare_unconditional_syntax testPhi := "φ1"

/-- Fake hypergeometric syntax for testing. -/
scoped syntax (name := fakeHypergeometricSyntax) num noWs testPhi noWs num : term

open Lean Elab Term

/-- Elaboration for testing syntax. -/
@[term_elab fakeHypergeometricSyntax]
meta def fakeHypergeometricElab : TermElab := fun stx _typ? ↦ match stx with
  | `(fakeHypergeometricSyntax| $r:num$_:testPhi$s:num) =>
    return mkApp2 (mkConst ``fakeHypergeometric) (mkNatLit r.getNat) (mkNatLit s.getNat)
  | _ => throwUnsupportedSyntax

/-- info: fakeHypergeometric 1 2 : Nat -/
#guard_msgs in
#check 1φ12

/-- info: 1φ12 -/
#guard_msgs in
run_meta do
  let stx ← `(testPhi|φ1)
  let r ← `(num|1)
  let s ← `(num|2)
  let term ← `(fakeHypergeometricSyntax| $r:num$stx:testPhi$s:num)
  logInfo term

end Test

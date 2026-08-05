module

import QSeriesLib.Tactic.Attr.Register
public meta import Init.Grind.Cases
public meta import Init.Grind.Ext
import Lean.Expr
public meta import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin

/-! # `reduceNatFin` simp set

Wrappers around `Nat.reduce*` and `Fin.reduce*` simprocs, registered to the `reduceNatFin` simp
set so they can be invoked via `simp [reduceNatFin]` (and thus opted into per-call rather than
globally).
-/

@[expose] public section

open Lean

/-- Wrapper for `Nat.reduceAdd` registrable to custom simp sets. -/
dsimproc Nat.reduceAdd' (_ + _) := Nat.reduceAdd
/-- Wrapper for `Nat.reduceAnd`. -/
dsimproc Nat.reduceAnd' (_ &&& _) := Nat.reduceAnd
/-- Wrapper for `Nat.reduceBEq`. -/
dsimproc Nat.reduceBEq' (_ == _) := Nat.reduceBEq
/-- Wrapper for `Nat.reduceBNe`. -/
dsimproc Nat.reduceBNe' (_ != _) := Nat.reduceBNe
/-- Wrapper for `Nat.reduceBeqDiff`. -/
simproc Nat.reduceBeqDiff' (_ == _) := Nat.reduceBeqDiff
/-- Wrapper for `Nat.reduceBneDiff`. -/
simproc Nat.reduceBneDiff' (_ != _) := Nat.reduceBneDiff
/-- Wrapper for `Nat.reduceDiv`. -/
dsimproc Nat.reduceDiv' (_ / _) := Nat.reduceDiv
/-- Wrapper for `Nat.reduceDvd`. -/
simproc Nat.reduceDvd' (_ ∣ _) := Nat.reduceDvd
/-- Wrapper for `Nat.reduceEqDiff`. -/
simproc Nat.reduceEqDiff' (_ = _) := Nat.reduceEqDiff
/-- Wrapper for `Nat.reduceGT`. -/
simproc Nat.reduceGT' (_ > _) := Nat.reduceGT
/-- Wrapper for `Nat.reduceGcd`. -/
dsimproc Nat.reduceGcd' (Nat.gcd _ _) := Nat.reduceGcd
/-- Wrapper for `Nat.reduceLT`. -/
simproc Nat.reduceLT' (_ < _) := Nat.reduceLT
/-- Wrapper for `Nat.reduceLeDiff`. -/
simproc Nat.reduceLeDiff' (_ ≤ _) := Nat.reduceLeDiff
/-- Wrapper for `Nat.reduceMod`. -/
dsimproc Nat.reduceMod' (_ % _) := Nat.reduceMod
/-- Wrapper for `Nat.reduceMul`. -/
dsimproc Nat.reduceMul' (_ * _) := Nat.reduceMul
/-- Wrapper for `Nat.reduceOr`. -/
dsimproc Nat.reduceOr' (_ ||| _) := Nat.reduceOr
/-- Wrapper for `Nat.reducePow`. -/
dsimproc Nat.reducePow' (_ ^ _) := Nat.reducePow
/-- Wrapper for `Nat.reduceShiftLeft`. -/
dsimproc Nat.reduceShiftLeft' (_ <<< _) := Nat.reduceShiftLeft
/-- Wrapper for `Nat.reduceShiftRight`. -/
dsimproc Nat.reduceShiftRight' (_ >>> _) := Nat.reduceShiftRight
/-- Wrapper for `Nat.reduceSub`. -/
dsimproc Nat.reduceSub' (_ - _) := Nat.reduceSub
/-- Wrapper for `Nat.reduceSubDiff`. -/
simproc Nat.reduceSubDiff' (_ - _) := Nat.reduceSubDiff
/-- Wrapper for `Nat.reduceSucc`. -/
dsimproc Nat.reduceSucc' (Nat.succ _) := Nat.reduceSucc
/-- Wrapper for `Nat.reduceXor`. -/
dsimproc Nat.reduceXor' (_ ^^^ _) := Nat.reduceXor

attribute [reduceNatFin_proc] Nat.reduceAdd' Nat.reduceAnd' Nat.reduceBEq' Nat.reduceBNe'
  Nat.reduceBeqDiff' Nat.reduceBneDiff' Nat.reduceDiv' Nat.reduceDvd' Nat.reduceEqDiff'
  Nat.reduceGT' Nat.reduceGcd' Nat.reduceLT' Nat.reduceLeDiff' Nat.reduceMod' Nat.reduceMul'
  Nat.reduceOr' Nat.reducePow' Nat.reduceShiftLeft' Nat.reduceShiftRight' Nat.reduceSub'
  Nat.reduceSubDiff' Nat.reduceSucc' Nat.reduceXor'

example : 3 + 8 * 5 / 3 - 1 = 15 := by simp only [reduceNatFin]

/-- Wrapper for `Fin.reduceAdd`. -/
dsimproc Fin.reduceAdd' (_ + _) := Fin.reduceAdd
/-- Wrapper for `Fin.reduceAddNat`. -/
dsimproc Fin.reduceAddNat' (Fin.addNat _ _) := Fin.reduceAddNat
/-- Wrapper for `Fin.reduceAnd`. -/
dsimproc Fin.reduceAnd' (_ &&& _) := Fin.reduceAnd
/-- Wrapper for `Fin.reduceBEq`. -/
dsimproc Fin.reduceBEq' (_ == _) := Fin.reduceBEq
/-- Wrapper for `Fin.reduceBNe`. -/
dsimproc Fin.reduceBNe' (_ != _) := Fin.reduceBNe
/-- Wrapper for `Fin.reduceCastAdd`. -/
dsimproc Fin.reduceCastAdd' (Fin.castAdd _ _) := Fin.reduceCastAdd
/-- Wrapper for `Fin.reduceCastLE`. -/
dsimproc Fin.reduceCastLE' (Fin.castLE _ _) := Fin.reduceCastLE
/-- Wrapper for `Fin.reduceCastLT`. -/
dsimproc Fin.reduceCastLT' (Fin.castLT _ _) := Fin.reduceCastLT
/-- Wrapper for `Fin.reduceCastSucc`. -/
dsimproc Fin.reduceCastSucc' (Fin.castSucc _) := Fin.reduceCastSucc
/-- Wrapper for `Fin.reduceDiv`. -/
dsimproc Fin.reduceDiv' (_ / _) := Fin.reduceDiv
/-- Wrapper for `Fin.reduceEq`. -/
simproc Fin.reduceEq' (_ = _) := Fin.reduceEq
/-- Wrapper for `Fin.reduceFinMk`. -/
dsimproc Fin.reduceFinMk' (Fin.mk _ _) := Fin.reduceFinMk
/-- Wrapper for `Fin.reduceGE`. -/
simproc Fin.reduceGE' (_ ≥ _) := Fin.reduceGE
/-- Wrapper for `Fin.reduceGT`. -/
simproc Fin.reduceGT' (_ > _) := Fin.reduceGT
/-- Wrapper for `Fin.reduceLE`. -/
simproc Fin.reduceLE' (_ ≤ _) := Fin.reduceLE
/-- Wrapper for `Fin.reduceLT`. -/
simproc Fin.reduceLT' (_ < _) := Fin.reduceLT
/-- Wrapper for `Fin.reduceLast`. -/
dsimproc Fin.reduceLast' (Fin.last _) := Fin.reduceLast
/-- Wrapper for `Fin.reduceMod`. -/
dsimproc Fin.reduceMod' (_ % _) := Fin.reduceMod
/-- Wrapper for `Fin.reduceMul`. -/
dsimproc Fin.reduceMul' (_ * _) := Fin.reduceMul
/-- Wrapper for `Fin.reduceNatAdd`. -/
dsimproc Fin.reduceNatAdd' (Fin.natAdd _ _) := Fin.reduceNatAdd
/-- Wrapper for `Fin.reduceNe`. -/
simproc Fin.reduceNe' (_ ≠ _) := Fin.reduceNe
/-- Wrapper for `Fin.reduceOfNat`. -/
dsimproc Fin.reduceOfNat' (Fin.ofNat _ _) := Fin.reduceOfNat
/-- Wrapper for `Fin.reduceOr`. -/
dsimproc Fin.reduceOr' (_ ||| _) := Fin.reduceOr
/-- Wrapper for `Fin.reducePred`. -/
dsimproc Fin.reducePred' (Fin.pred _ _) := Fin.reducePred
/-- Wrapper for `Fin.reduceRev`. -/
dsimproc Fin.reduceRev' (Fin.rev _) := Fin.reduceRev
/-- Wrapper for `Fin.reduceShiftLeft`. -/
dsimproc Fin.reduceShiftLeft' (_ <<< _) := Fin.reduceShiftLeft
/-- Wrapper for `Fin.reduceShiftRight`. -/
dsimproc Fin.reduceShiftRight' (_ >>> _) := Fin.reduceShiftRight
/-- Wrapper for `Fin.reduceSub`. -/
dsimproc Fin.reduceSub' (_ - _) := Fin.reduceSub
/-- Wrapper for `Fin.reduceSubNat`. -/
dsimproc Fin.reduceSubNat' (Fin.subNat _ _ _) := Fin.reduceSubNat
/-- Wrapper for `Fin.reduceSucc`. -/
dsimproc Fin.reduceSucc' (Fin.succ _) := Fin.reduceSucc
/-- Wrapper for `Fin.reduceXor`. -/
dsimproc Fin.reduceXor' (_ ^^^ _) := Fin.reduceXor

attribute [reduceNatFin_proc] Fin.reduceAdd' Fin.reduceAddNat' Fin.reduceAnd' Fin.reduceBEq'
  Fin.reduceBNe' Fin.reduceCastAdd' Fin.reduceCastLE' Fin.reduceCastLT' Fin.reduceCastSucc'
  Fin.reduceDiv' Fin.reduceEq' Fin.reduceFinMk' Fin.reduceGE' Fin.reduceGT' Fin.reduceLE'
  Fin.reduceLT' Fin.reduceLast' Fin.reduceMod' Fin.reduceMul' Fin.reduceNatAdd' Fin.reduceNe'
  Fin.reduceOfNat' Fin.reduceOr' Fin.reducePred' Fin.reduceRev' Fin.reduceShiftLeft'
  Fin.reduceShiftRight' Fin.reduceSub' Fin.reduceSubNat' Fin.reduceSucc' Fin.reduceXor'

/-- Reduce `Fin.val` for concrete `Fin` values. -/
dsimproc [reduceNatFin] Fin.reduceVal (Fin.val _) := fun e ↦ do
  let (``Fin.val, #[nE, iE]) := e.getAppFnArgs | return .continue
  let (some n, some i) := (nE.nat?, iE.nat?) | return .continue
  return .done <| mkNatLit (i % n)

example : Fin.mk (n := 5) (2 * 1 % 1 + 1) (by omega) = 1 := by simp only [reduceNatFin]

example : (4 : Fin 3).val = 1 := by simp only [reduceNatFin]

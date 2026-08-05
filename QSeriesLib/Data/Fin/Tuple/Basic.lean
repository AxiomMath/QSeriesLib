module

public import QSeriesLib.Util.Qq
public import Mathlib.Data.Fin.Tuple.Basic
public meta import Mathlib.Util.Qq

/-! # Basic `Fin n → α` tuples
-/

@[expose] public section

@[simp] theorem Fin.consEquiv_apply' {n : ℕ} (α : Fin (n + 1) → Type*)
    (p : α 0 × ((i : Fin n) → α i.succ)) : Fin.consEquiv α p = Fin.cons p.1 p.2 := rfl

open Lean Meta Qq

/-- A simproc to reduce `Fin.tail (Fin.tail (Fin.tail ...)) i` for concrete `i`. -/
dsimproc ↓ Fin.reduce_tail (Fin.tail _ _) := fun e ↦ do
  let mut body := e
  let (``Fin.tail, #[nE, _, b, iE]) := body.getAppFnArgs | return .continue
  body := b
  let mut depth := 1
  let some n ← (evalNat nE).run | return .continue
  let some i := iE.nat? | return .continue
  while True do
    let (``Fin.tail, #[_, _, b]) := body.getAppFnArgs | break
    body := b
    depth := depth + 1
  have ndE := mkNatLitQ (n + depth)
  return .done <| mkApp body <| ← mkOfNatQ q(Fin $ndE) (i + depth)

example (f : Fin 100 → ℕ) :
    Fin.tail (Fin.tail (Fin.tail f)) 55 = f 58 := by
  simp only [↓Fin.reduce_tail]

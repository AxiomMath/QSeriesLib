module

public import Qq.Macro
public meta import Qq.MetaM

/-! # `Qq` helpers

Small utilities for constructing `Qq` terms.
-/

@[expose] public section

open Lean Meta Qq

/-- Create a `True` or `False` expression from a `Bool`. -/
meta def Qq.mkPropLitQ (b : Bool) : Q(Prop) :=
  if b then q(True) else q(False)

/-- Construct a `Qq` term for `(OfNat.ofNat n : α)` given a universe-polymorphic type `α`. -/
meta def Qq.mkOfNatQ {u} (α : Q(Type $u)) (n : Nat) : MetaM Q($α) := do
  have nE : Q(Nat) := mkRawNatLit n
  let _ ← synthInstanceQ q(OfNat $α $nE)
  return q((OfNat.ofNat $nE : $α))

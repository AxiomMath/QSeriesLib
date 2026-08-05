module

public meta import Lean.Meta.Tactic.Simp.Attr -- shake: keep
import Lean.Meta.Tactic.Simp.RegisterCommand

/-! # Simp attribute registration

Registers the `reduceNatFin` simp attribute used by `QSeriesLib.Tactic.ReduceNatFin`.
-/

@[expose] public section

/-- Simprocs to reduce `Nat` and `Fin` expressions. -/
register_simp_attr reduceNatFin

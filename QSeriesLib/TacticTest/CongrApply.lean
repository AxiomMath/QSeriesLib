module

import QSeriesLib.Tactic.CongrApply
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Continuity.Init

/-! # Tests for `congr_apply`
-/

@[expose] public section

example (A : Prop) (P Q : ℕ → Prop) (ih : ∀ x, A → P x → Q x)
    (h : ∀ x, A ∧ P x) : ∀ x, A ∧ Q x := by
  congr_apply h
  exact ih

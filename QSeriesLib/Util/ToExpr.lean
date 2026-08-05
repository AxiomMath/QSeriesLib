module

public import Mathlib.Data.Rat.Init
public import Mathlib.Order.TypeTags

/-! # ToExpr instances for `WithBot ℚ` and `WithTop ℚ` -/

@[expose] public section

namespace Lean

open Qq

instance instToExprWithBotRat : ToExpr (WithBot ℚ) where
  toExpr x := match x with
    | ⊥ => q(⊥ : WithBot ℚ)
    | (x : ℚ) => q($x : WithBot ℚ)
  toTypeExpr := q(WithBot ℚ)

instance instToExprWithTopRat : ToExpr (WithTop ℚ) where
  toExpr x := match x with
    | ⊤ => q(⊤ : WithTop ℚ)
    | (x : ℚ) => q($x : WithTop ℚ)
  toTypeExpr := q(WithTop ℚ)

end Lean

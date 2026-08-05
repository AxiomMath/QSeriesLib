module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.Algebra.GroupWithZero.Pi

/-! # Group lemmas for `Π i, G i`
-/

@[expose] public section

namespace Pi

/-- Evaluation of functions into an indexed collection of monoids with zero at a point is a
monoid-with-zero homomorphism. This is `Function.eval i` as a `MonoidWithZeroHom`. -/
@[simps!]
def evalMonoidWithZeroHom {ι : Type*} (M : ι → Type*) [∀ i, MonoidWithZero (M i)] (i : ι) :
    ((i : ι) → M i) →*₀ M i where
  __ := Pi.evalMonoidHom _ _
  map_zero' := rfl

end Pi

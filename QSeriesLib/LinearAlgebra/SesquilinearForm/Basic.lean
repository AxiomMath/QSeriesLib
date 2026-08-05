module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-! # Basic sesquilinear form lemmas
-/

@[expose] public section

namespace LinearMap
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- Generalisation of `LinearMap.IsSymm` to bilinear maps with a separate codomain. -/
@[mk_iff isSymm'_def] structure IsSymm' (B : LinearMap.BilinMap R M N) : Prop where
  eq (x y) : B x y = B y x

@[simp] theorem isSymm'_eq_isSymm : IsSymm' (R := R) (M := M) = IsSymm := by
  ext; simp [isSymm'_def, isSymm_def]

end LinearMap

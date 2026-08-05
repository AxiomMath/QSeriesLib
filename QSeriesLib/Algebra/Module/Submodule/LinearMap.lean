module

import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-! # Linear maps between submodules
-/

@[expose] public section

namespace LinearMap

theorem multisetSum_apply {R R₂ M N : Type*}
    [Semiring R] [Semiring R₂] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R₂ N] {σ : R →+* R₂} (f : Multiset (M →ₛₗ[σ] N)) (b : M) :
    f.sum b = (f.map (· b)).sum :=
  map_multiset_sum ((AddMonoidHom.eval b).comp toAddMonoidHom') f

end LinearMap

module

import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

/-! # Constructions of summable families
-/

@[expose] public section

namespace Summable

/-- For rewriting in the opposite direction of `tsum_prod`. -/
theorem tsum_tsum {α β γ : Type*} [AddCommGroup α] [UniformSpace α]
    [IsUniformAddGroup α] [CompleteSpace α] [T0Space α] {f : β → γ → α} (h : Summable f.uncurry) :
    ∑' b, ∑' c, f b c = ∑' p : β × γ, f p.1 p.2 :=
  h.tsum_prod.symm

end Summable

module

public import Mathlib.Topology.Separation.Hausdorff

/-! # Hausdorff spaces
-/

@[expose] public section

open Filter Topology

namespace Filter.Tendsto

/-- Expensive because of function unification. If `x_n → x` and `f` and `g` are continuous and
`f x_n = g x_n` for all `n`, then `f x = g x`. -/
theorem congr_continuous
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
    (f g : α → β) (hf : Continuous f) (hg : Continuous g) {ι : Type*} {x : ι → α}
    {L : α} {F : Filter ι} (ht : Filter.Tendsto x F (𝓝 L)) [F.NeBot]
    (h : ∀ i, f (x i) = g (x i)) : f L = g L := by
  refine tendsto_nhds_unique ((hf.tendsto L).comp ht) ?_
  convert (hg.tendsto L).comp ht using 1; grind

end Filter.Tendsto

module

public import Mathlib.RingTheory.PowerSeries.PiTopology

/-! # Product topology on power series
-/

@[expose] public section

open Finset Filter Topology

namespace PowerSeries

variable {R : Type*} [CommRing R] {ι : Type*} (k : ℕ) (s : Finset ι) (φ : R⟦X⟧) (f : ι → R⟦X⟧)

theorem coeff_mul_prod_of_lt_order_sub_one (H : ∀ i ∈ s, k < (f i - 1).order) :
  (φ * ∏ i ∈ s, f i).coeff k = φ.coeff k := by
  convert coeff_mul_prod_one_sub_of_lt_order k s φ (fun i ↦ 1 - f i)
    (by simpa [show ∀ i, 1 - f i = -(f i - 1) by intro; ring, -neg_sub])
  simp

variable {f}

lemma coeff_finset_prod_eq
    [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {N : ι} {i : ℕ} (hi : ∀ m ≥ N, i < (f m - 1).order) {S : Finset ι} (hS : Finset.Iio N ⊆ S) :
    (∏ m ∈ S, f m).coeff i = (∏ j ∈ Finset.Iio N, f j).coeff i := by
  rw [← prod_sdiff hS, mul_comm, coeff_mul_prod_of_lt_order_sub_one _ _ _ _ (by grind)]

lemma eventually_coeff_eq
    [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {N : ι} {i : ℕ} (hi : ∀ m ≥ N, i < (f m - 1).order) :
    ∀ᶠ S in atTop, (∏ m ∈ S, f m).coeff i = (∏ j ∈ Finset.Iio N, f j).coeff i := by
  rw [Filter.eventually_atTop]
  exact ⟨Finset.Iio N, fun S hS ↦ coeff_finset_prod_eq hi hS⟩

namespace WithPiTopology

section CommSemiring

variable {R : Type*} [TopologicalSpace R] [CommSemiring R]
  {ι : Type*} {a : ι → R⟦X⟧} {L : SummationFilter ι}

theorem coeff_tsum [T2Space R] [L.NeBot] (ha : Summable a L) (n : ℕ) :
    (∑'[L] i, a i).coeff n = ∑'[L] i, (a i).coeff n :=
  ha.map_tsum _ <| continuous_coeff _ _

theorem tendsto_coeff_prod_coeff_tprod (ha : Multipliable a L) (n : ℕ) :
    Tendsto (∏ i ∈ ·, a i |>.coeff n) L.filter (𝓝 <| (∏'[L] i, a i).coeff n) :=
  .comp ((continuous_coeff _ _).tendsto _) ha.hasProd

end CommSemiring

section CommRing

variable {R : Type*} [TopologicalSpace R] [CommRing R]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] {a : ι → R⟦X⟧}
  {L : SummationFilter ι}

lemma multipliable_of_tendsto_order_sub_one
    (h : Tendsto (fun m ↦ (a m - 1).order) atTop (𝓝 ⊤)) : Multipliable a := by
  convert multipliable_one_add_of_tendsto_order_atTop_nhds_top _ h
  all_goals first | rfl | ring

lemma multipliable_one_sub_of_tendsto_order
    (h : Tendsto (fun m ↦ (a m).order) atTop (𝓝 ⊤)) : Multipliable (1 - a ·) :=
  multipliable_of_tendsto_order_sub_one <| by simpa

theorem coeff_tprod_of_lt_order_sub_one
    [T2Space R] [L.NeBot] [hl : L.LeAtTop] (h : Multipliable a L)
    {N : ι} {i : ℕ} (hi : ∀ m ≥ N, i < (a m - 1).order) :
    (∏'[L] m, a m).coeff i = (∏ j ∈ Finset.Iio N, a j).coeff i :=
  tendsto_nhds_unique_of_eventuallyEq ((continuous_coeff R i).continuousAt.tendsto.comp
    h.hasProd) tendsto_const_nhds <| (eventually_coeff_eq hi).filter_mono hl.le_atTop

theorem coeff_tprod_one_sub_of_lt_order
    [T2Space R] [L.NeBot] [hl : L.LeAtTop] (h : Multipliable (1 - a ·) L)
    {N : ι} {i : ℕ} (hi : ∀ m ≥ N, i < (a m).order) :
    (∏'[L] m, (1 - a m)).coeff i = (∏ j ∈ Finset.Iio N, (1 - a j)).coeff i :=
  coeff_tprod_of_lt_order_sub_one h <| by simpa

end CommRing

end PowerSeries.WithPiTopology

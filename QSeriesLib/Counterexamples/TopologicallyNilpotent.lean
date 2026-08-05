module

import QSeriesLib.Algebra.Group.Pi.Lemmas
import QSeriesLib.Topology.Algebra.Nonarchimedean.Basic -- shake: keep
import QSeriesLib.Topology.Algebra.TopologicallyNilpotent
import QSeriesLib.Topology.MetricSpace.Ultra.Basic -- shake: keep
import Mathlib.Analysis.SpecificLimits.Basic -- shake: keep
import Mathlib.Data.ZMod.Basic -- shake: keep
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

/-! # Counterexamples for topological nilpotence

We show that in a strongly nonarchimedean ring, the set of topologically nilpotent elements
need not be a neighborhood of zero, and the set of units of the form `1 - x` need not be
a neighborhood of zero.
-/

@[expose] public section

open Finset Filter Topology

theorem setOf_isTopologicalNilpotent_notMem_nhds_zero
    {ι : Type*} [Infinite ι]
    {R : ι → Type*} [∀ i, TopologicalSpace (R i)] [∀ i, T1Space (R i)]
    [∀ i, MonoidWithZero (R i)] [∀ i, Nontrivial (R i)] :
    {x : (i : ι) → R i | IsTopologicallyNilpotent x} ∉ nhds 0 := fun h ↦ by
  classical
  simp_rw [nhds_pi, Filter.mem_pi', Pi.zero_apply] at h
  obtain ⟨I, t, h0t, hin⟩ := h
  obtain ⟨i₀, hi₀⟩ := exists_not_mem_of_card_lt_enatCard (s := I) (by simp)
  have key : Pi.single i₀ 1 ∈ Set.pi I t := fun i hi ↦ by
    rw [Pi.single_eq_of_ne (by grind)]
    exact mem_of_mem_nhds (h0t _)
  simpa [hi₀] using (hin key).map (φ := Pi.evalMonoidWithZeroHom _ i₀) (continuous_apply _)

example : ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
    (_ : StrongNonarchimedeanRing R) (_ : CompleteSpace R) (_ : T2Space R),
    ¬{x : R | IsTopologicallyNilpotent x} ∈ nhds 0 :=
  let : UniformSpace (ZMod 2) := ⊥
  ⟨ℕ → ZMod 2, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
  setOf_isTopologicalNilpotent_notMem_nhds_zero⟩

theorem setOf_isUnit_one_sub_notMem_nhds_zero
    {ι : Type*} [Infinite ι]
    {R : ι → Type*} [∀ i, TopologicalSpace (R i)] [∀ i, Ring (R i)] [∀ i, Nontrivial (R i)] :
    {x : (i : ι) → R i | IsUnit (1 - x)} ∉ nhds 0 := fun h ↦ by
  classical
  simp_rw [nhds_pi, Filter.mem_pi', Pi.zero_apply] at h
  obtain ⟨I, t, h0t, hin⟩ := h
  obtain ⟨i₀, hi₀⟩ := exists_not_mem_of_card_lt_enatCard (s := I) (by simp)
  have key : Pi.single i₀ 1 ∈ Set.pi I t := fun i hi ↦ by
    rw [Pi.single_eq_of_ne (by grind)]
    exact mem_of_mem_nhds (h0t _)
  simpa [hi₀] using (hin key).map (Pi.evalMonoidHom _ i₀)

example : ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
    (_ : StrongNonarchimedeanRing R) (_ : CompleteSpace R) (_ : T2Space R),
    ¬{x : R | IsUnit (1 - x)} ∈ nhds 0 :=
  let : UniformSpace (ZMod 2) := ⊥
  ⟨ℕ → ZMod 2, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
  setOf_isUnit_one_sub_notMem_nhds_zero⟩

example : ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
    (_ : StrongNonarchimedeanRing R) (_ : CompleteSpace R) (_ : T2Space R)
    (a : R) (q : R), IsTopologicallyNilpotent q ∧ ∀ n, ¬ IsTopologicallyNilpotent (a * q ^ n) :=
  ⟨ℕ → ℚ_[2], _, _, inferInstance, inferInstance, inferInstance, inferInstance,
  fun n ↦ 2⁻¹ ^ n, fun n ↦ 2,
  by simpa [IsTopologicallyNilpotent, tendsto_pi_nhds,
    tendsto_zero_iff_norm_tendsto_zero (E := ℚ_[2])] using
    (by exact_mod_cast Padic.norm_p_lt_one : ‖(2 : ℚ_[2])‖ < 1),
  fun n hn ↦ by simpa using hn.map (φ := Pi.evalRingHom _ n) (continuous_apply _)⟩

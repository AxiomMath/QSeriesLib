module

public import QSeriesLib.LinearAlgebra.Submodule.IsRat.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Basic

/-! # Polyhedral Cones, i.e. Finite intersections of halfspaces

This file is concerned with the finite intersections of halfspaces, where a halfspace is a set of
the form `{x | 0 ≤ L x}` where `L` is a linear functional.

## Fundamental results

- It is topologically closed.

TODO: Investigate `Mathlib/Analysis/Convex/Cone/`.

-/

@[expose] public section

/-- A polyhedral cone is a finite intersection of halfspaces `{x | 0 ≤ L i ⬝ᵥ x}`. -/
def polyhedralCone {R : Type*} [Semiring R] [LE R]
    {n ι : Type*} [Fintype n] (L : ι → n → R) : Set (n → R) :=
  {x | ∀ i, 0 ≤ L i ⬝ᵥ x}

namespace PolyhedralCone

section defs
variable {R : Type*} [Semiring R]
  {n ι : Type*} [Fintype n] (L : ι → n → R)

/-- The set of active constraints at `x`, i.e. indices `i` where `L i ⬝ᵥ x = 0`. -/
def nullSet (x : n → R) : Set ι := {i | L i ⬝ᵥ x = 0}

@[simp] theorem mem_nullSet (x : n → R) (i : ι) : i ∈ nullSet L x ↔ L i ⬝ᵥ x = 0 := Iff.rfl

/-- The subspace of vectors satisfying the constraints in `I` with equality. -/
def nullSpace (I : Set ι) : Set (n → R) := {x | ∀ i ∈ I, L i ⬝ᵥ x = 0}

/-- The set of vectors satisfying the constraints in `I` strictly. -/
def posSpace [LT R] (I : Set ι) : Set (n → R) := {x | ∀ i ∈ I, 0 < L i ⬝ᵥ x}

theorem mem_nullSpace_inter_posSpace [PartialOrder R] (x : n → R) (hx : x ∈ polyhedralCone L) :
    x ∈ nullSpace L (nullSet L x) ∩ posSpace L (nullSet L x)ᶜ := by
  simp_rw [nullSet, nullSpace, posSpace]
  refine ⟨fun i hi ↦ hi, fun i hi ↦ (hx i).lt_of_ne' hi⟩

theorem nullSpace_inter_posSpace_subset [PartialOrder R] (I : Set ι) :
    nullSpace L I ∩ posSpace L Iᶜ ⊆ polyhedralCone L := fun _x hx i ↦
  by_cases (p := i ∈ I) (fun hi ↦ (hx.1 i hi).ge) (fun hi ↦ (hx.2 i hi).le)

theorem smul_mem_polyhedralCone
    {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {n ι : Type*} [Fintype n] (L : ι → n → R)
    {x : n → R} {c : R} (hx : x ∈ polyhedralCone L) (hc : 0 ≤ c) :
    c • x ∈ polyhedralCone L := by
  intro i
  rw [dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hx i)

@[simp] theorem of_empty [LE R] [IsEmpty ι] : polyhedralCone L = .univ := by simp [polyhedralCone]

@[simp] theorem of_single_one [PartialOrder R] [DecidableEq n] :
    polyhedralCone (fun j : n ↦ Pi.single j (1 : R)) = .Ici 0 := by
  ext
  simp [polyhedralCone, Pi.le_def, dotProduct, Pi.single_apply, Finset.sum_ite_eq']

end defs

section topology

theorem isClosed_polyhedralCone
    {R : Type*} [Semiring R] [Preorder R] [TopologicalSpace R]
    [OrderClosedTopology R] [IsTopologicalSemiring R]
    {n ι : Type*} [Fintype n] (L : ι → n → R) :
    IsClosed (polyhedralCone L) := by
  simp_rw [polyhedralCone, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage <| by fun_prop

theorem isOpen_posSpace
    {R : Type*} [Semiring R] [Preorder R] [TopologicalSpace R]
    [OrderTopology R] [IsTopologicalSemiring R]
    {n ι : Type*} [Fintype n] [Finite ι] (L : ι → n → R) (I : Set ι) :
    IsOpen (posSpace L I) := by
  simp_rw [posSpace, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
    (isOpen_Ioi' _).preimage <| by fun_prop

theorem isRat_nullSpace
    {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {n ι : Type*} [Fintype n] (L : ι → n → R) (I : Set ι) :
    (nullSpace (algebraMap R S <| L · ·) I).IsRat R := .forall₂ fun i _ ↦ .dotProduct (L i)

end topology

end PolyhedralCone

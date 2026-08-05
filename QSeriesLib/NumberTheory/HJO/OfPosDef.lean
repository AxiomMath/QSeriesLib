module

public import QSeriesLib.LinearAlgebra.PolyhedralCone
import QSeriesLib.NumberTheory.HJO.Basic
public import QSeriesLib.NumberTheory.HJO.Defs
import QSeriesLib.Order.Filter.Unbounded.PosDefInt
import QSeriesLib.RingTheory.LaurentSeriesRedo.Topology
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Holomorphic Jacobi-style identities from positive definite forms
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Filter Unbounded NumericalSemigroup PowerSeries

namespace HJO

/-- The indexing type that proves that `cone` is a polyhedral cone. -/
def ConeIndex (G : Finset ℕ) (a b : ℕ) : Type :=
  G ⊕ { i // i ∈ G ∧ i + a ∈ G } ⊕ { i // i ∈ G ∧ i + b ∈ G }

/-- The finset proving that `ConeIndex` is a fintype. -/
def coneIndexUniv (G : Finset ℕ) (a b : ℕ) : Finset (ConeIndex G a b) :=
  G.attach.disjSum <|
    ((G.filter (· + a ∈ G)).attach.map (Equiv.subtypeEquivProp (by simp)).toEmbedding).disjSum
    ((G.filter (· + b ∈ G)).attach.map (Equiv.subtypeEquivProp (by simp)).toEmbedding)

@[simp] theorem mem_coneIndexUniv {G : Finset ℕ} {a b : ℕ} (i : ConeIndex G a b) :
    i ∈ coneIndexUniv G a b := by
  obtain _ | _ | _ := i <;> simp [coneIndexUniv, ConeIndex]

instance (G : Finset ℕ) (a b : ℕ) : Fintype (ConeIndex G a b) where
  elems := coneIndexUniv G a b
  complete := mem_coneIndexUniv

/-- The function that proves that `cone` is a polyhedral cone. -/
def coneFun (G : Finset ℕ) (a b : ℕ) : ConeIndex G a b → G → ℤ
  | .inl i => Pi.single i 1
  | .inr (.inl i) => Pi.single ⟨i.1 + a, i.2.2⟩ 1 - Pi.single ⟨i, i.2.1⟩ 1
  | .inr (.inr i) => Pi.single ⟨i.1 + b, i.2.2⟩ 1 - Pi.single ⟨i, i.2.1⟩ 1

@[simp] theorem polyhedralCone_coneFun_eq_cone (G : Finset ℕ) (a b : ℕ) :
    polyhedralCone (coneFun G a b) = cone' G a b := by
  simp [polyhedralCone, ConeIndex, cone', coneFun]

open scoped DiscreteTopology

theorem summable_of_posDefOn (G : Finset ℕ) (a b : ℕ)
    (hG : G = (finspan {a, b}).gaps) (hq : (Q' G a b).PosDefOn (cone' G a b)) :
    Summable fun n ↦ (∏ i, multiplicand G a b n i) * X ^ ((Q' G a b) n).toNat := by
  refine ((Subtype.val_injective (p := (· ∈ cone' G a b))).summable_iff ?_).mp <|
    (toNat_of_posDefOn_int hq _ (polyhedralCone_coneFun_eq_cone ..).symm).summable_mul_pow
  simpa [Set.subset_def, Finset.prod_eq_zero_iff] using
    Set.compl_subset_compl_of_subset (iInter_support_multiplicand_subset_cone G a b hG)

theorem z_eq_coe_zNat (a b : ℕ) (hq : (Q a b).PosDefOn (cone a b)) :
    Z a b = zNat a b := by
  unfold Z Z' zNat zNat'
  rw [(summable_of_posDefOn _ a b rfl hq).map_tsum _ (by fun_prop)]
  simp_rw [map_mul, map_pow, LaurentSeries₁.coe_X, LaurentSeries₁.xPow_pow, one_mul]
  congr! 2 with n
  by_cases hm : ∏ i, multiplicand (finspan {a, b}).gaps a b n i = 0
  · rw [hm]; simp
  congr 2
  exact .symm <| Int.natCast_toNat_eq_self.mpr <| hq.nonneg <|
    iInter_support_multiplicand_subset_cone _ a b rfl (by simpa [Finset.prod_eq_zero_iff] using hm)

theorem conjecture_iff_conjecture' (a b : ℕ) (hq : (Q a b).PosDefOn (cone a b)) :
    Conjecture a b ↔ Conjecture' a b := by
  unfold Conjecture Conjecture'
  rw [z_eq_coe_zNat a b hq, LaurentSeries₁.coe_inj]

end HJO

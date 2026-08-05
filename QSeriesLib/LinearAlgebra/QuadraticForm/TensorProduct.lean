module

import QSeriesLib.Algebra.Module.Submodule.LinearMap
import QSeriesLib.Data.Finset.Sym
import QSeriesLib.Data.List.Sym
import QSeriesLib.Data.Multiset.Bind
import QSeriesLib.Data.Multiset.Sym
public import QSeriesLib.LinearAlgebra.QuadraticForm.Basic
public import QSeriesLib.LinearAlgebra.SesquilinearForm.Basic
import QSeriesLib.LinearAlgebra.TensorProduct.Defs
public import QSeriesLib.LinearAlgebra.TensorProduct.RightNeg
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Tensor product of quadratic forms
-/

@[expose] public section

open TensorProduct QuadraticMap LinearMap

namespace QuadraticMap

section right_neg
open RightNeg

variable {R A M₁ M₂ N₁ N₂ : Type*}
  [CommSemiring R] [CommSemiring A]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N₁] [AddCommGroup N₂]
  [Module A M₁] [Module R N₁] [Module A N₁] [Module R M₂] [Module R N₂]
  (B₁ : LinearMap.BilinMap A M₁ N₁) (hB₁ : B₁.IsSymm') (Q₂ : QuadraticMap R M₂ N₂)

/-- Auxiliary function computing the bilinear-tensor-multiply on a list of pairs. -/
def bilinTMulAux (L : List (M₁ × M₂)) : N₁ ⊗[R] N₂ :=
  (L.sym2.map <| Sym2.lift ⟨fun x y ↦ B₁ x.1 y.1 ⊗ₜ[R] polar' Q₂ x.2 y.2,
    fun _ _ ↦ by simp [hB₁.eq, polar'_comm]⟩).sum -
  (L.map fun p ↦ B₁ p.1 p.1 ⊗ₜ[R] Q₂ p.2).sum

theorem bilinTMulAux_eq_multiset (L : List (M₁ × M₂)) :
    bilinTMulAux B₁ hB₁ Q₂ L =
    ((L : Multiset (M₁ × M₂)).sym2.map <| Sym2.lift ⟨fun x y ↦ B₁ x.1 y.1 ⊗ₜ[R] polar' Q₂ x.2 y.2,
      fun _ _ ↦ by simp [hB₁.eq, polar'_comm]⟩).sum -
    ((L : Multiset (M₁ × M₂)).map fun p ↦ B₁ p.1 p.1 ⊗ₜ[R] Q₂ p.2).sum := rfl

@[simp] theorem bilinTMulAux_zero_left (x : M₁) : bilinTMulAux B₁ hB₁ Q₂ [(x, 0)] = 0 := by
  simp [bilinTMulAux]

@[simp] theorem bilinTMulAux_zero_right (y : M₂) : bilinTMulAux B₁ hB₁ Q₂ [(0, y)] = 0 := by
  simp [bilinTMulAux]

@[simp] theorem bilinTMulAux_nil : bilinTMulAux B₁ hB₁ Q₂ [] = 0 := by
  simp [bilinTMulAux]

@[simp] theorem bilinTMulAux_add_left (a b : M₁) (c : M₂) :
    bilinTMulAux B₁ hB₁ Q₂ [(a, c), (b, c)] = bilinTMulAux B₁ hB₁ Q₂ [(a + b, c)] := by
  simp [bilinTMulAux, add_tmul, hB₁.eq b a]
  abel

@[simp] theorem bilinTMulAux_add_right (a : M₁) (b c : M₂) :
    bilinTMulAux B₁ hB₁ Q₂ [(a, b), (a, c)] = bilinTMulAux B₁ hB₁ Q₂ [(a, b + c)] := by
  simp [bilinTMulAux]
  simp [polar', tmul_sub']
  abel

theorem bilinTMulAux_append_comm (x y : List (M₁ × M₂)) :
    bilinTMulAux B₁ hB₁ Q₂ (x ++ y) = bilinTMulAux B₁ hB₁ Q₂ (y ++ x) := by
  simp [bilinTMulAux_eq_multiset, ← Multiset.coe_add, add_comm]

variable [Algebra R A] [Module R M₁] [IsScalarTower R A M₁] [IsScalarTower R A N₁]

open Multiset in
theorem bilinTMulAux_append (x y : List (M₁ × M₂)) :
    bilinTMulAux B₁ hB₁ Q₂ (x ++ y) = bilinTMulAux B₁ hB₁ Q₂ x + bilinTMulAux B₁ hB₁ Q₂ y +
      B₁.tmul (polarBilin' Q₂) (Quotient.mk _ <| .ofList x) (Quotient.mk _ <| .ofList y) := by
  simp_rw [bilinTMulAux_eq_multiset, ← coe_add, sym2_add, map_add, sum_add, map_map,
    Function.comp_def, sum_map_product_eq_sum_sum, Function.uncurry, Sym2.lift_mk,
    quotientMk_eq_multisetSum]
  rw [map_multiset_sum (s := Multiset.map _ (.ofList x)), multisetSum_apply]
  simp_rw [map_multiset_sum, map_map, Function.comp_def, BilinMap.tensorDistrib_tmul,
    polarBilin'_apply_apply]
  abel

@[simp] theorem bilinTMulAux_smul_comm (r : R) (a : M₁) (b : M₂) :
    bilinTMulAux B₁ hB₁ Q₂ [(r • a, b)] = bilinTMulAux B₁ hB₁ Q₂ [(a, r • b)] := by
  simp [bilinTMulAux, QuadraticMap.map_smul, smul_smul, smul_tmul]

theorem bilinTMulAux_lifts (x y : FreeAddMonoid (M₁ × M₂)) (rel : addConGen (Eqv R M₁ M₂) x y) :
    bilinTMulAux B₁ hB₁ Q₂ x.toList = bilinTMulAux B₁ hB₁ Q₂ y.toList := by
  induction rel with
  | of x y rel => induction rel <;> simp [bilinTMulAux_append_comm]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add r₁ r₂ ih₁ ih₂ =>
    simp [bilinTMulAux_append, *,
      Quotient.sound (s := (addConGen (Eqv R M₁ M₂)).toSetoid) r₁,
      Quotient.sound (s := (addConGen (Eqv R M₁ M₂)).toSetoid) r₂]

/-- The function underlying `bilinTMul`, lifted from lists to the tensor product quotient. -/
def bilinTMulToFun (x : M₁ ⊗[R] M₂) : (N₁ ⊗[R] N₂) :=
  Quotient.liftOn x (bilinTMulAux B₁ hB₁ Q₂ ∘ FreeAddMonoid.toList) (bilinTMulAux_lifts B₁ hB₁ Q₂)

theorem bilinTMulToFun_sum_tmul' (s : List (M₁ × M₂)) :
    bilinTMulToFun B₁ hB₁ Q₂ (s.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum =
    (s.sym2.map <| Sym2.lift ⟨fun x y ↦ B₁ x.1 y.1 ⊗ₜ[R] polar' Q₂ x.2 y.2,
      fun _ _ ↦ by simp [hB₁.eq, polar'_comm]⟩).sum -
    (s.map fun p ↦ B₁ p.1 p.1 ⊗ₜ[R] Q₂ p.2).sum := by
  rw [← quotientMk_eq_sum]
  rfl

theorem bilinTMulToFun_sum_tmul {ι : Type*} (s : Finset ι) (f₁ : ι → M₁) (f₂ : ι → M₂) :
    bilinTMulToFun B₁ hB₁ Q₂ (∑ i ∈ s, f₁ i ⊗ₜ[R] f₂ i) =
    ∑ p ∈ s.sym2, p.lift ⟨fun x y ↦ B₁ (f₁ x) (f₁ y) ⊗ₜ[R] polar' Q₂ (f₂ x) (f₂ y),
      fun _ _ ↦ by simp [hB₁.eq, polar'_comm]⟩ -
    ∑ i ∈ s, B₁ (f₁ i) (f₁ i) ⊗ₜ[R] Q₂ (f₂ i) := by
  classical
  obtain ⟨s, hs, rfl⟩ := Finset.exists_list_nodup_eq s
  rw [List.sym2_toFinset, List.sum_toFinset _ hs, List.sum_toFinset _ hs.sym2,
    List.sum_toFinset _ hs]
  change bilinTMulToFun B₁ hB₁ Q₂ (s.map ((fun p ↦ p.1 ⊗ₜ[R] p.2) ∘ fun i ↦ (f₁ i, f₂ i))).sum = _
  rw [← List.map_map, bilinTMulToFun_sum_tmul', List.sym2_map, List.map_map, List.map_map,
    Sym2.lift_comp_map]
  rfl

/-- `QuadraticMap.tensorDistrib` cannot be fully generalised, but it can be generalised to the
case where `Q₁` is generated by a **symmetric** bilinear form. -/
def bilinTMul : QuadraticMap A (M₁ ⊗[R] M₂) (N₁ ⊗[R] N₂) where
  toFun := bilinTMulToFun B₁ hB₁ Q₂
  toFun_smul r x := by
    obtain ⟨s, rfl⟩ := exists_finset x
    simp_rw [Finset.smul_sum, smul_tmul', bilinTMulToFun_sum_tmul, map_smul, smul_sub,
      Finset.smul_sum, LinearMap.smul_apply, smul_smul]
    congr! with x
    obtain ⟨⟨x, y⟩, rfl⟩ := x.mk_surjective
    simp [smul_tmul']
  exists_companion' := ⟨_, fun x y ↦ Quotient.inductionOn₂ x y fun x y ↦
    bilinTMulAux_append B₁ hB₁ Q₂ x y⟩

@[simp] theorem bilinTMul_tmul (x : M₁) (y : M₂) :
    bilinTMul B₁ hB₁ Q₂ (x ⊗ₜ[R] y) = B₁ x x ⊗ₜ[R] Q₂ y := by
  change bilinTMulAux B₁ hB₁ Q₂ [(x, y)] = _
  simp [bilinTMulAux, two_smul, tmul_add]

@[simp] theorem polar'_bilinTMul (x y : M₁ ⊗[R] M₂) :
    polar' (bilinTMul B₁ hB₁ Q₂) x y = (B₁.tmul Q₂.polarBilin') x y := by
  refine Quotient.inductionOn₂ x y fun x y ↦ ?_
  change bilinTMulAux B₁ hB₁ Q₂ (x.toList ++ y.toList) -
    bilinTMulAux B₁ hB₁ Q₂ x.toList - bilinTMulAux B₁ hB₁ Q₂ y.toList = _
  rw [bilinTMulAux_append]
  abel

@[simp] theorem polarBilin'_bilinTMul :
    polarBilin' (bilinTMul B₁ hB₁ Q₂) = B₁.tmul Q₂.polarBilin' := by ext; simp

end right_neg

end QuadraticMap

namespace QuadraticForm
variable {R : Type*} (A : Type*) {M : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A]

/-- Generalises `QuadraticForm.baseChange`. -/
def baseChange' (Q : QuadraticForm R M) : QuadraticForm A (A ⊗[R] M) :=
  LinearMap.compQuadraticMap (TensorProduct.AlgebraTensorModule.rid R A A) <|
    Q.bilinTMul (LinearMap.mul A A) (by simp [isSymm_def, mul_comm])

@[simp] theorem baseChange'_tmul (Q : QuadraticForm R M) (x : A) (y : M) :
    Q.baseChange' A (x ⊗ₜ[R] y) = Q y • (x * x) := by
  simp [baseChange']

end QuadraticForm

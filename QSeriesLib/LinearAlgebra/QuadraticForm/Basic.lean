module

import QSeriesLib.Data.Finset.Prod
import QSeriesLib.Data.Finset.Sym
import QSeriesLib.Data.Sym.Sym2
import QSeriesLib.LinearAlgebra.Matrix.SesquilinearForm
import QSeriesLib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Basic quadratic form lemmas
-/

@[expose] public section

open Finset LinearMap

namespace QuadraticMap

theorem isSymm_polarBilin {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) : LinearMap.IsSymm Q.polarBilin where
  eq x y := by simp [polar, add_comm, sub_right_comm]

/-- Generalises `QuadraticMap.polar`. -/
def polar' {M N : Type*} [Add M] [Sub N] (f : M → N) (x y : M) : N := f (x + y) - f x - f y

@[simp] theorem polar'_eq_polar {M N : Type*} [AddCommGroup M] [AddCommGroup N] :
    polar' (M := M) (N := N) = polar := rfl

/-- Generalises `QuadraticMap.map_add`. -/
theorem map_add' {M N : Type*} [Add M] [AddCommGroup N]
    (f : M → N) (x y : M) : f (x + y) = f x + f y + polar' f x y := by
  rw [polar']
  abel

theorem polar'_add {M N : Type*} [Add M] [AddCommGroup N]
    (f g : M → N) (x y : M) : polar' (f + g) x y = polar' f x y + polar' g x y := by
  simp [polar']
  abel

theorem polar'_smul {M N α : Type*} [Add M] [AddGroup N] [DistribSMul α N]
    (f : M → N) (c : α) (x y : M) : polar' (c • f) x y = c • polar' f x y := by
  simp [polar', smul_sub]

variable {R M M₁ M₂ N ι : Type*} [CommSemiring R]
  [AddCommMonoid M] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommGroup N]
  [Module R M] [Module R M₁] [Module R M₂] [Module R N]

@[grind =] theorem polar'_comm (f : M → N) (x y : M) : polar' f x y = polar' f y x := by
  unfold polar'
  abel_nf

/-- Generalises `QuadraticMap.polarSym2`. -/
def polarSym2' (f : M → N) : Sym2 M → N := Sym2.lift ⟨polar' f, by simp [polar'_comm]⟩

@[simp] theorem polarSym2'_mk (f : M → N) (a b : M) :
    polarSym2' f s(a, b) = polar' f a b := rfl

variable (Q : QuadraticMap R M N)

theorem exists_bilin_eq_polar' : ∃ B : LinearMap.BilinMap R M N, (B · ·) = polar' Q := by
  obtain ⟨B, h⟩ := Q.exists_companion
  refine ⟨B, ?_⟩
  ext x y
  simp [polar', h]
  abel

@[simp]
theorem polar'_add_left (x₁ x₂ y : M) : polar' Q (x₁ + x₂) y = polar' Q x₁ y + polar' Q x₂ y := by
  obtain ⟨B, h⟩ := Q.exists_bilin_eq_polar'
  simp [← h]

@[simp]
theorem polar'_add_right (x y₁ y₂ : M) : polar' Q x (y₁ + y₂) = polar' Q x y₁ + polar' Q x y₂ := by
  obtain ⟨B, h⟩ := Q.exists_bilin_eq_polar'
  simp [← h]

@[simp]
theorem polar'_smul_left (α : R) (x y : M) : polar' Q (α • x) y = α • polar' Q x y := by
  obtain ⟨B, h⟩ := Q.exists_bilin_eq_polar'
  simp [← h]

@[simp]
theorem polar'_smul_right (α : R) (x y : M) : polar' Q x (α • y) = α • polar' Q x y := by
  obtain ⟨B, h⟩ := Q.exists_bilin_eq_polar'
  simp [← h]

/-- Generalises `QuadraticMap.polarBilin`. -/
def polarBilin' : LinearMap.BilinMap R M N := .mk₂ _ (polar' Q)
  (polar'_add_left Q) (polar'_smul_left Q) (polar'_add_right Q) (polar'_smul_right Q)

@[simp] theorem polarBilin'_apply_apply (x y : M) : Q.polarBilin' x y = polar' Q x y := rfl

theorem polar'_sum_left {s : Finset ι} {f : ι → M} {y : M} :
    polar' Q (∑ i ∈ s, f i) y = ∑ i ∈ s, polar' Q (f i) y := by
  simp [← polarBilin'_apply_apply]

theorem polar'_sum_right {s : Finset ι} {f : ι → M} {x : M} :
    polar' Q x (∑ i ∈ s, f i) = ∑ i ∈ s, polar' Q x (f i) :=
  map_sum (Q.polarBilin' x) _ _

@[simp, grind =] theorem polar'_self (x : M) : polar' Q x x = 2 • Q x := by
  simp [polar', Q.map_add_self]; abel

@[simp] theorem _root_.LinearMap.BilinMap.polar'_toQuadraticMap
    {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommGroup N] [Module R M] [Module R N]
    (B : LinearMap.BilinMap R M N) (x y : M) :
    polar' B.toQuadraticMap x y = B x y + B y x := by
  simp [polar']
  abel

theorem map_sum_of_decEq [DecidableEq ι] {s : Finset ι} {f : ι → M} :
    Q (∑ i ∈ s, f i) = ∑ i ∈ s, Q (f i) + ∑ p ∈ s.sym2 with ¬p.IsDiag, polarSym2' Q (p.map f) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s his ih =>
    simp_rw +contextual [sum_cons, map_add', ih, sym2_cons, sum_filter, sum_disjUnion, sum_map,
      sum_cons, Sym2.mkEmbedding_apply, Sym2.mk_isDiag_iff, not_true, ite_false, zero_add,
      Sym2.map_mk, polarSym2'_mk, ← polarBilin'_apply_apply, _root_.map_sum,
      polarBilin'_apply_apply, show ∀ x ∈ s, i ≠ x by grind, not_false_eq_true, ite_true]
    abel

theorem map_sum'' {s : Finset ι} {f : ι → M} :
    Q (∑ i ∈ s, f i) = ∑ p ∈ s.sym2, polarSym2' Q (p.map f) - ∑ i ∈ s, Q (f i) := by
  classical
  rw [map_sum_of_decEq, ← sum_filter_not_add_sum_filter s.sym2 Sym2.IsDiag, Sym2.filter_sym2_isDiag,
    sum_image Sym2.diag_injective.injOn]
  simp [polar'_self, ← smul_sum]
  abel

theorem map_sum_smul {s : Finset ι} {c : ι → R} {f : ι → M} :
    Q (∑ i ∈ s, c i • f i) = ∑ p ∈ s.sym2, (p.map c).mul • polarSym2' Q (p.map f) -
      ∑ i ∈ s, (c i * c i) • Q (f i) := by
  rw [map_sum'']
  congr! 2 with x hx
  · obtain ⟨⟨x, y⟩, rfl⟩ := x.mk_surjective
    simp [smul_smul, mul_comm]
  · simp [QuadraticMap.map_smul]

/-- Generalises `QuadraticMap.map_sum`. -/
theorem map_sum_of_linearOrder [LinearOrder ι] (f : ι → M) (s : Finset ι) :
    Q (∑ i ∈ s, f i) = ∑ i ∈ s, Q (f i) + ∑ i ∈ s, ∑ j ∈ s with i < j, polar' Q (f i) (f j) := by
  rw [map_sum_of_decEq, sum_sym2_filter_not_isDiag, filter_offDiag_lt_eq]
  simp [Sym2.map_mk, sum_filter, sum_product]

theorem map_finsuppSum_of_linearOrder {α : Type*} [Zero α] [LinearOrder ι]
    (f : ι → α → M) (s : ι →₀ α) :
    Q (s.sum f) = s.sum (fun i a ↦ Q (f i a)) +
      s.sum (fun i a ↦ s.sum fun j b ↦ if i < j then polar' Q (f i a) (f j b) else 0) := by
  simp [Finsupp.sum, map_sum_of_linearOrder, sum_filter]

theorem ext_basis (b : Module.Basis ι R M) {Q₁ Q₂ : QuadraticMap R M N}
    (single : ∀ i, Q₁ (b i) = Q₂ (b i))
    (add : ∀ i j, Q₁ (b i + b j) = Q₂ (b i + b j)) :
    Q₁ = Q₂ := by
  have key (p : Sym2 ι) : polarSym2' Q₁ (p.map b) = polarSym2' Q₂ (p.map b) := by
    obtain ⟨⟨x, y⟩, rfl⟩ := p.mk_surjective
    simp [polar', single, add]
  ext x
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  simp_rw [map_sum_smul, single, key]

theorem ext_basis_polar' (b : Module.Basis ι R M) {Q₁ Q₂ : QuadraticMap R M N}
    (single : ∀ i, Q₁ (b i) = Q₂ (b i))
    (polar : ∀ i j, polar' Q₁ (b i) (b j) = polar' Q₂ (b i) (b j)) :
    Q₁ = Q₂ :=
  ext_basis b (by simp [single]) (by simp [map_add', single, polar])

/-- This avoids summing over the same entries twice. More concretely, if
`f s(0, 0) = 1` and `f s(0, 1) = 1` and `f s(1, 1) = 1` then we get `x^2 + xy + y^2`. -/
def finsuppOfSym2ToFun (f : Sym2 ι → N) (x : ι →₀ R) : N :=
  ∑ p ∈ x.support.sym2, (p.map x).mul • f p

theorem finsuppOfSym2ToFun_apply (f : Sym2 ι → N) (x : ι →₀ R) :
    finsuppOfSym2ToFun f x = ∑ p ∈ x.support.sym2, (p.map x).mul • f p := rfl

theorem finsuppOfSym2ToFun_eq_coe_of_linearOrder [LinearOrder ι] (f : Sym2 ι → N) :
    finsuppOfSym2ToFun (R := R) f =
      LinearMap.BilinMap.toQuadraticMap (Finsupp.linearCombination R fun i ↦
        Finsupp.linearCombination R fun j ↦ if i ≤ j then f s(i, j) else 0) := by
  ext x
  conv_rhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum_of_decEq, finsuppOfSym2ToFun_apply,
    ← sum_filter_add_sum_filter_not x.support.sym2 Sym2.IsDiag,
    Sym2.filter_sym2_isDiag, sum_image Sym2.diag_injective.injOn]
  congr! 2 with i _ ij hij
  · simp [smul_smul]
  · obtain ⟨⟨i, j⟩, rfl⟩ := ij.mk_surjective
    simp [polar', Sym2.eq_swap (a := j) (b := i), smul_add, smul_smul, mul_comm (x j) (x i)]
    simp at hij
    grind

/-- If `f s(0, 0) = 1` and `f s(0, 1) = 1` and `f s(1, 1) = 1` then we get `x^2 + xy + y^2`. -/
def finsuppOfSym2 (f : Sym2 ι → N) : QuadraticMap R (ι →₀ R) N where
  toFun := finsuppOfSym2ToFun f
  toFun_smul c x := by
    obtain ⟨_, _⟩ := exists_wellFoundedLT ι
    rw [finsuppOfSym2ToFun_eq_coe_of_linearOrder, QuadraticMap.map_smul]
  exists_companion' := by
    obtain ⟨_, _⟩ := exists_wellFoundedLT ι
    rw [finsuppOfSym2ToFun_eq_coe_of_linearOrder]
    exact exists_companion' _

theorem finsuppOfSym2_of_linearOrder [LinearOrder ι] (f : Sym2 ι → N) :
    finsuppOfSym2 f = LinearMap.BilinMap.toQuadraticMap (Finsupp.linearCombination R fun i ↦
      Finsupp.linearCombination R fun j ↦ if i ≤ j then f s(i, j) else 0) := by
  ext x
  dsimp [finsuppOfSym2]
  rw [finsuppOfSym2ToFun_eq_coe_of_linearOrder, BilinMap.toQuadraticMap_apply]

@[simp] theorem finsuppOfSym2_single (f : Sym2 ι → N) (i : ι) (c : R) :
    finsuppOfSym2 f (Finsupp.single i c) = (c * c) • f s(i, i) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  rw [finsuppOfSym2_of_linearOrder]
  simp [smul_smul]

@[simp] theorem finsuppOfSym2_single_add_single [DecidableEq ι]
    (f : Sym2 ι → N) (i j : ι) (c d : R) :
    finsuppOfSym2 f (Finsupp.single i c + Finsupp.single j d) =
    if i = j then (c + d) ^ 2 • f s(i, i)
    else (c * c) • f s(i, i) + (d * d) • f s(j, j) + (c * d) • f s(i, j) := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  rw [finsuppOfSym2_of_linearOrder]
  simp only [BilinMap.toQuadraticMap_apply, map_add, Finsupp.linearCombination_single,
    LinearMap.add_apply, LinearMap.smul_apply, le_refl, ↓reduceIte, smul_ite, smul_zero,
    smul_smul, Sym2.eq_swap (a := j) (b := i)]
  obtain h | rfl | h := lt_trichotomy i j
  · grind
  · simp [← add_smul]
    ring_nf
  · grind [mul_comm]

@[simp] theorem polar'_finsuppOfSym2_single_single [DecidableEq ι]
    (f : Sym2 ι → N) (i j : ι) (c d : R) :
    polar' (finsuppOfSym2 f) (Finsupp.single i c) (Finsupp.single j d) =
    (if i = j then 2 * c * d else c * d) • f s(i, j) := by
  classical
  rw [polar', finsuppOfSym2_single_add_single]
  split_ifs <;> simp [add_sq, add_smul, _root_.sq c, _root_.sq d] <;> grind

variable (R N ι) in
/-- Linear equivalence between functions on `Sym2 ι` and quadratic maps on `ι →₀ R`. -/
noncomputable def finsuppLEquiv [DecidableEq ι] :
    (Sym2 ι → N) ≃ₗ[R] QuadraticMap R (ι →₀ R) N := .symm <|
  { toFun Q p := p.lift ⟨fun i j ↦ if i = j then Q (Finsupp.single i 1) else
      polar' Q (Finsupp.single i 1) (Finsupp.single j 1), by grind⟩
    invFun f := finsuppOfSym2 f
    map_add' Q₁ Q₂ := funext fun p ↦ by
      obtain ⟨⟨i, j⟩, rfl⟩ := p.mk_surjective
      simp [polar'_add]
      grind
    map_smul' Q c := funext fun p ↦ by
      obtain ⟨⟨i, j⟩, rfl⟩ := p.mk_surjective
      simp [polar'_smul]
    left_inv Q := ext_basis Finsupp.basisSingleOne (by simp) fun i j ↦ by
      simp [QuadraticMap.map_add']
      split_ifs with h
      · simp [h, two_smul]
      · grind
    right_inv f := funext fun p ↦ by
      obtain ⟨⟨i, j⟩, rfl⟩ := p.mk_surjective
      simp
      grind }

@[simp] theorem finsuppLEquiv_single_one [DecidableEq ι] (f : Sym2 ι → N) (i : ι) :
    finsuppLEquiv R N ι f (Finsupp.single i 1) = f s(i, i) := by
  simp [finsuppLEquiv]

@[simp] theorem finsuppLEquiv_single_one_add_single_one [DecidableEq ι] (f : Sym2 ι → N) (i j : ι) :
    finsuppLEquiv R N ι f (Finsupp.single i 1 + Finsupp.single j 1) =
    f s(i, i) + f s(j, j) + (if i = j then 2 else 1) • f s(i, j) := by
  simp [finsuppLEquiv]
  split_ifs with h
  · simp [h, add_sq, add_smul, two_smul, add_assoc]
  · grind

@[simp] theorem finsuppLEquiv_symm_mk [DecidableEq ι] (Q : QuadraticMap R (ι →₀ R) N) (i j : ι) :
    (finsuppLEquiv R N ι).symm Q s(i, j) =
    if i = j then Q (Finsupp.single i 1)
      else polar' Q (Finsupp.single i 1) (Finsupp.single j 1) := rfl

/-- Precomposition by a linear equivalence as a linear equivalence on quadratic maps. -/
@[simps!] def congrLeft (e : M₁ ≃ₗ[R] M₂) : QuadraticMap R M₁ N ≃ₗ[R] QuadraticMap R M₂ N where
  toFun Q := Q.comp e.symm
  invFun Q := Q.comp e
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv Q := by ext; simp
  right_inv Q := by ext; simp

variable (N) in
/-- If `f s(0, 0) = 1` and `f s(0, 1) = 1` and `f s(1, 1) = 1` then we get `x^2 + xy + y^2`. -/
noncomputable def piSym2LEquiv [DecidableEq ι] (b : Module.Basis ι R M) :
    (Sym2 ι → N) ≃ₗ[R] QuadraticMap R M N :=
  (finsuppLEquiv R N ι).trans <| congrLeft b.repr.symm

@[simp] theorem piSym2LEquiv_apply [DecidableEq ι]
    (b : Module.Basis ι R M) (f : Sym2 ι → N) (i : ι) :
    piSym2LEquiv N b f (b i) = f s(i, i) := by simp [piSym2LEquiv]

@[simp] theorem piSym2LEquiv_apply_add_apply [DecidableEq ι]
    (b : Module.Basis ι R M) (f : Sym2 ι → N) (i j : ι) :
    piSym2LEquiv N b f (b i + b j) =
    f s(i, i) + f s(j, j) + (if i = j then 2 else 1) • f s(i, j) := by
  simp [piSym2LEquiv]

@[simp] theorem piSym2LEquiv_symm_mk [DecidableEq ι]
    (b : Module.Basis ι R M) (Q : QuadraticMap R M N) (i j : ι) :
    (piSym2LEquiv N b).symm Q s(i, j) =
    if i = j then Q (b i) else polar' Q (b i) (b j) := by
  simp [piSym2LEquiv, polar']

@[simp] theorem polar'_compQuadraticMap {P : Type*} [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] P) (Q : QuadraticMap R M N) (x y : M) :
    polar' (f.compQuadraticMap Q) x y = f (polar' Q x y) := by
  simp [polar']

section PosDefOn

variable {R M M' N : Type*}
  [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  [PartialOrder N] [AddCommMonoid N] [Module R N]
  (Q : QuadraticMap R M N) (S : Set M)

/-- A positive definite quadratic form on a subset is positive on nonzero vectors in that subset. -/
def PosDefOn : Prop := ∀ x ∈ S, x ≠ 0 → 0 < Q x

variable {Q} in
theorem PosDef.posDefOn (hQ : Q.PosDef) (S : Set M) : Q.PosDefOn S := fun x _ ↦ hQ x

variable {Q S}

theorem posDefOn_def : Q.PosDefOn S ↔ ∀ x ∈ S, x ≠ 0 → 0 < Q x := Iff.rfl

@[simp] theorem posDefOn_univ : Q.PosDefOn Set.univ ↔ Q.PosDef := by simp [posDefOn_def, PosDef]

namespace PosDefOn

section basic
variable (hQ : Q.PosDefOn S) {x} (hxs : x ∈ S)
include hQ hxs

theorem le_zero_iff : Q x ≤ 0 ↔ x = 0 := by grind [posDefOn_def]

theorem nonneg : 0 ≤ Q x := by
  obtain rfl | hx0 := eq_or_ne x 0 <;> grind [posDefOn_def]

theorem anisotropic (hqx : Q x = 0) : x = 0 := by grind [posDefOn_def]
end basic

@[nontriviality]
theorem of_subsingleton [Subsingleton M] (Q : QuadraticMap R M N) (S : Set M) :
    Q.PosDefOn S := by
  simp [posDefOn_def, Subsingleton.elim _ (0 : M)]

theorem comp_preimage_of_injective
    {Q : QuadraticMap R M' N} {S : Set M'} (hQ : Q.PosDefOn S)
    (e : M →ₗ[R] M') (he : (⇑e).Injective) :
    (Q.comp e).PosDefOn (e ⁻¹' S) :=
  fun _x hexs hx ↦ hQ _ hexs <| (map_ne_zero_iff _ he).mpr hx

theorem image_of_comp
    {Q : QuadraticMap R M' N} {S : Set M} (e : M →ₗ[R] M') (hQ : (Q.comp e).PosDefOn S) :
    Q.PosDefOn (e '' S) := by
  rintro - ⟨x, hxs, rfl⟩ hx
  exact hQ _ hxs <| by grind

theorem of_comp_preimage
    {Q : QuadraticMap R M' N} {S : Set M'}
    (e : M →ₗ[R] M') (he : (⇑e).Surjective) (hQ : (Q.comp e).PosDefOn (e ⁻¹' S)) :
    Q.PosDefOn S :=
  Set.image_preimage_eq S he ▸ hQ.image_of_comp e

theorem of_comp_equiv_preimage
    {Q : QuadraticMap R M' N} {S : Set M'}
    (e : M ≃ₗ[R] M') (hQ : (Q.comp e).PosDefOn (e ⁻¹' S)) :
    Q.PosDefOn S :=
  hQ.of_comp_preimage _ e.surjective

theorem mono
    {Q₁ Q₂ : QuadraticMap R M' N} {S : Set M'}
    (hq₁ : Q₁.PosDefOn S) (hq : ∀ x ∈ S, Q₁ x ≤ Q₂ x) : Q₂.PosDefOn S := by
  grind [posDefOn_def]

theorem subset
    {Q : QuadraticMap R M N} {S₁ S₂ : Set M} (hq : Q.PosDefOn S₂) (hS : S₁ ⊆ S₂) :
    Q.PosDefOn S₁ := by
  grind [posDefOn_def]

end PosDefOn

theorem posDefOn_comp_iff_image_of_injective
    (Q : QuadraticMap R M' N) (e : M →ₗ[R] M') (he : (⇑e).Injective) (S : Set M) :
    (Q.comp e).PosDefOn S ↔ Q.PosDefOn (e '' S) := by
  simp [posDefOn_def, he]

theorem posDefOn_comp_equiv_iff_image
    (Q : QuadraticMap R M' N) (e : M ≃ₗ[R] M') (S : Set M) :
    (Q.comp e).PosDefOn S ↔ Q.PosDefOn (e '' S) :=
  posDefOn_comp_iff_image_of_injective _ _ e.injective _

@[simp]
theorem posDefOn_comp_equiv_preimage_iff
    (Q : QuadraticMap R M' N) (e : M ≃ₗ[R] M') (S : Set M') :
    (Q.comp e).PosDefOn (e ⁻¹' S) ↔ Q.PosDefOn S := by
  simp [posDefOn_comp_equiv_iff_image, Set.image_preimage_eq _ e.surjective]

@[simp]
theorem posDef_comp_equiv_iff
    (Q : QuadraticMap R M' N) (e : M ≃ₗ[R] M') :
    (Q.comp e.toLinearMap).PosDef ↔ Q.PosDef := by
  simp [← posDefOn_univ, posDefOn_comp_equiv_iff_image]

theorem PosDef.comp_equiv {Q : QuadraticMap R M' N} (hQ : Q.PosDef) (e : M ≃ₗ[R] M') :
    (Q.comp e.toLinearMap).PosDef := by simpa

theorem PosDef.comp {Q : QuadraticMap R M' N} (hQ : Q.PosDef)
    {e : M →ₗ[R] M'} (he : (⇑e).Injective) :
    (Q.comp e).PosDef := by
  simp_rw [← posDefOn_univ, posDefOn_comp_iff_image_of_injective _ _ he]
  exact hQ.posDefOn _

theorem PosDef.of_comp_equiv {Q : QuadraticMap R M' N} {e : M ≃ₗ[R] M'}
    (heQ : (Q.comp e.toLinearMap).PosDef) : Q.PosDef := by simpa using heQ

theorem posDef_smul_iff
    [Preorder R] [PosSMulStrictMono R N] [PosSMulReflectLT R N]
    {c : R} (hc : 0 < c) (Q : QuadraticMap R M N) :
    (c • Q).PosDef ↔ Q.PosDef := by
  simp_rw [PosDef, _root_.smul_apply, smul_pos_iff_of_pos_left hc]

theorem PosDef.of_smul_pos
    [Preorder R] [PosSMulStrictMono R N] [PosSMulReflectLT R N]
    {c : R} (hc : 0 < c) {Q : QuadraticMap R M N} (hcq : (c • Q).PosDef) :
    Q.PosDef := (posDef_smul_iff hc Q).mp hcq

theorem PosDef.smul_pos
    [Preorder R] [PosSMulStrictMono R N] [PosSMulReflectLT R N]
    {c : R} (hc : 0 < c) {Q : QuadraticMap R M N} (hQ : Q.PosDef) :
    (c • Q).PosDef := (posDef_smul_iff hc Q).mpr hQ

end PosDefOn

end QuadraticMap

namespace Matrix

section comm_semiring
variable {R n : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]

/-- The quadratic form associated to a matrix `M`, sending `v` to `∑ i, ∑ j, M i j * v i * v j`.

This overrides `Matrix.toQuadraticForm'` as the simp-NF. -/
def toQuadraticForm : Matrix n n R →ₗ[R] QuadraticForm R (n → R) where
  toFun M := BilinMap.toQuadraticMap <| toLinearMap₂' R M
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem toQuadraticForm_eq_vecMul_dotProduct (M : Matrix n n R) (v : n → R) :
    M.toQuadraticForm v = v ᵥ* M ⬝ᵥ v := by
  simp [toQuadraticForm, toLinearMap₂'_apply', dotProduct_mulVec]

theorem toQuadraticForm_eq_sum_sum (M : Matrix n n R) (v : n → R) :
    M.toQuadraticForm v = ∑ i, ∑ j, M i j * v i * v j := by
  simp [toQuadraticForm, toLinearMap₂'_apply]
  simp [mul_comm, mul_left_comm]

theorem toQuadraticForm_eq_sum_mulVec (M : Matrix n n R) (v : n → R) :
    M.toQuadraticForm v = ∑ i, (M *ᵥ v) i * v i := by
  simp [toQuadraticForm_eq_sum_sum, mulVec_eq_sum, sum_mul]
  simp [mul_comm, mul_left_comm]

@[simp] theorem toQuadraticForm_single_one (M : Matrix n n R) (i : n) :
    M.toQuadraticForm (Pi.single i 1) = M i i := by
  simp [toQuadraticForm_eq_sum_sum, Pi.single_apply]

@[simp] theorem toQuadraticForm_single_one_add_single_one (M : Matrix n n R) (i j : n) :
    M.toQuadraticForm (Pi.single i 1 + Pi.single j 1) = M i i + M j j + M i j + M j i := by
  simp [toQuadraticForm_eq_sum_sum, Pi.single_apply, mul_add, sum_add_distrib]
  abel

theorem toQuadraticForm_diagonal_eq_sum (v x : n → R) :
    (diagonal v).toQuadraticForm x = ∑ i,  v i * x i ^ 2 := by
  simp [toQuadraticForm_eq_sum_sum, diagonal_apply, ite_mul, zero_mul, mul_assoc, _root_.sq]

@[simp] theorem comp_piCongr_toQuadraticForm
    {n' : Type*} [Fintype n'] [DecidableEq n']
    (e : n ≃ n') (M : Matrix n' n' R) :
    M.toQuadraticForm.comp (LinearEquiv.piCongrLeft R (fun _ ↦ R) e) =
    (M.submatrix e e).toQuadraticForm := by
  ext x
  simp [toQuadraticForm_eq_sum_sum, ← e.sum_comp]

end comm_semiring

section ordered_semiring
variable {R n : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  [Fintype n] [DecidableEq n]

theorem toQuadraticForm_mono_on_Ici_zero
    {Q₁ Q₂ : Matrix n n R} (hq : ∀ i j, Q₁ i j ≤ Q₂ i j)
    (x : n → R) (hx : 0 ≤ x) :
    Q₁.toQuadraticForm x ≤ Q₂.toQuadraticForm x := by
  rw [toQuadraticForm_eq_sum_sum, toQuadraticForm_eq_sum_sum]
  refine sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ ?_
  grw [hq] <;> exact hx _

end ordered_semiring

section comm_ring
variable {R n : Type*} [Fintype n] [DecidableEq n] [CommRing R]

theorem toQuadraticForm'_apply (M : Matrix n n R) (v : n → R) :
    M.toQuadraticForm' v = ∑ i, ∑ j, M i j * v i * v j :=
  toQuadraticForm_eq_sum_sum M v

/-- We override `toQuadraticForm'` in mathlib into `toQuadraticForm` as the simp-NF. -/
@[simp] theorem toQuadraticForm'_eq_toQuadraticForm :
    toQuadraticForm' (R := R) (n := n) = toQuadraticForm := rfl

theorem polar_toQuadraticForm (M : Matrix n n R) (x y : n → R) :
    QuadraticMap.polar M.toQuadraticForm x y = x ᵥ* (M + Mᵀ) ⬝ᵥ y := by
  simp_rw [vecMul_add, add_dotProduct, ← dotProduct_mulVec _ M, ← vecMul_transpose]
  simp only [QuadraticMap.polar, toQuadraticForm_eq_sum_sum, Pi.add_apply, ← sum_sub_distrib,
    dotProduct, vecMul, transpose_apply, mul_sum, sum_mul, ← sum_add_distrib]
  congr! 2 with i _ j _; ring

theorem polar_toQuadraticForm_of_isSymm (M : Matrix n n R) (hM : M.IsSymm) (x y : n → R) :
    QuadraticMap.polar M.toQuadraticForm x y = 2 • (x ᵥ* M ⬝ᵥ y) := by
  rw [polar_toQuadraticForm, hM.eq, two_smul, vecMul_add, add_dotProduct]

end comm_ring

section strict_ordered_ring
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {n : Type*} [Fintype n] [DecidableEq n]

theorem posDef_toQuadraticForm_diagonal_iff (v : n → R) :
    (Matrix.diagonal v).toQuadraticForm.PosDef ↔ ∀ i, 0 < v i := by
  refine ⟨fun h i ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa using h (Pi.single i 1) (by simp)
  · rw [toQuadraticForm_diagonal_eq_sum]
    simp_rw [funext_iff.not, not_forall, Pi.zero_apply] at hx
    obtain ⟨i, hi⟩ := hx
    exact sum_pos' (fun _ _ ↦ mul_nonneg (h _).le (sq_nonneg _))
      ⟨i, mem_univ _, mul_pos (h _) (sq_pos_iff.mpr hi)⟩

theorem _root_.QuadraticMap.PosDef.diagonal {v : n → R} (hv : ∀ i, 0 < v i) :
    (diagonal v).toQuadraticForm.PosDef := (posDef_toQuadraticForm_diagonal_iff v).mpr hv

end strict_ordered_ring

end Matrix

open QuadraticMap Matrix

namespace QuadraticForm

@[simp] theorem toQuadraticForm_toMatrix' {R n : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [Invertible (2 : R)] (Q : QuadraticForm R (n → R)) :
    Q.toMatrix'.toQuadraticForm = Q := by
  rw [← toQuadraticForm'_eq_toQuadraticForm]
  simp [Matrix.toQuadraticForm', QuadraticForm.toMatrix', associated, toQuadraticMap_associated]

theorem exists_isSymm_toQuadraticForm_eq {R n : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [Invertible (2 : R)] (Q : QuadraticForm R (n → R)) :
    ∃ M : Matrix n n R, M.IsSymm ∧ M.toQuadraticForm = Q :=
  ⟨_, Q.isSymm_toMatrix', Q.toQuadraticForm_toMatrix'⟩

theorem polarBilin_eq_zero_of_nonneg_of_apply_eq_zero
    {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M] [Module R M]
    {Q : QuadraticForm R M} (nonneg : ∀ x, 0 ≤ Q x) {x} (hx : Q x = 0) :
    Q.polarBilin x = 0 := by
  ext y
  rw [LinearMap.zero_apply, ← sq_eq_zero_iff]
  refine le_antisymm ?_ (by nlinarith)
  grw [LinearMap.BilinForm.apply_sq_le_of_symm _ (by simpa) Q.isSymm_polarBilin,
    polarBilin_apply_apply, polar_self, hx]
  simp

section nonneg
variable {n : Type*} [Fintype n] [DecidableEq n]
  {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {Q : QuadraticForm R (n → R)} (nonneg : ∀ x, 0 ≤ Q x)
include nonneg

theorem vecMul_toMatrix₂'_polarBilin_eq_zero_of_nonneg_of_apply_eq_zero {x} (hx : Q x = 0) :
    x ᵥ* Q.polarBilin.toMatrix₂' R = 0 := by
  refine dotProduct_eq_iff.mp fun y ↦ ?_
  rw [vecMul_toMatrix₂'_dotProduct, polarBilin_eq_zero_of_nonneg_of_apply_eq_zero nonneg hx]
  simp

theorem toMatrix₂'_polarBilin_mulVec_eq_zero_of_nonneg_of_apply_eq_zero {x} (hx : Q x = 0) :
    Q.polarBilin.toMatrix₂' R *ᵥ x = 0 := by
  rw [← vecMul_transpose, ← LinearMap.toMatrix₂'_flip, Q.isSymm_polarBilin.flip_eq_self,
    vecMul_toMatrix₂'_polarBilin_eq_zero_of_nonneg_of_apply_eq_zero nonneg hx]

theorem toMatrix₂'_polarBilin_mulVec_eq_zero_iff_apply_eq_zero_of_nonneg {x} :
    Q.polarBilin.toMatrix₂' R *ᵥ x = 0 ↔ Q x = 0 := by
  refine ⟨fun hx ↦ ?_, Q.toMatrix₂'_polarBilin_mulVec_eq_zero_of_nonneg_of_apply_eq_zero nonneg⟩
  replace hx := congr(x ⬝ᵥ $hx)
  simpa [dotProduct_mulVec] using hx

end nonneg

end QuadraticForm

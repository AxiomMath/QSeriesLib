module

import QSeriesLib.LinearAlgebra.Pi
public import QSeriesLib.LinearAlgebra.QuadraticForm.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Quadratic forms in a basis
-/

@[expose] public section

namespace QuadraticMap

/-- `finsuppLEquiv` specialized to `ι → R` via `Pi.basisFun`. -/
noncomputable def piSym2LEquivPi (R ι N : Type*) [CommSemiring R] [AddCommGroup N] [Module R N]
    [Fintype ι] [DecidableEq ι] : (Sym2 ι → N) ≃ₗ[R] QuadraticMap R (ι → R) N :=
  piSym2LEquiv N (Pi.basisFun R ι)

@[simp] theorem piSym2LEquivPi_single
    {R ι N : Type*} [CommSemiring R] [AddCommGroup N] [Module R N]
    [Fintype ι] [DecidableEq ι] (f : Sym2 ι → N) (i : ι) :
    piSym2LEquivPi R ι N f (Pi.single i 1) = f s(i, i) := by
  simpa [piSym2LEquivPi] using piSym2LEquiv_apply (Pi.basisFun R ι) f i

@[simp] theorem piSym2LEquivPi_single_add_single
    {R ι N : Type*} [CommSemiring R] [AddCommGroup N] [Module R N]
    [Fintype ι] [DecidableEq ι] (f : Sym2 ι → N) (i j : ι) :
    piSym2LEquivPi R ι N f (Pi.single i 1 + Pi.single j 1) =
    f s(i, i) + f s(j, j) + (if i = j then 2 else 1) • f s(i, j) := by
  simpa [piSym2LEquivPi] using piSym2LEquiv_apply_add_apply (Pi.basisFun R ι) f i j

@[simp] theorem piSym2LEquivPi_symm_mk
    {R ι N : Type*} [CommSemiring R] [AddCommGroup N] [Module R N]
    [Fintype ι] [DecidableEq ι] (Q : QuadraticMap R (ι → R) N) (i j : ι) :
    (piSym2LEquivPi R ι N).symm Q s(i, j) =
    if i = j then Q (Pi.single i 1) else polar' Q (Pi.single i 1) (Pi.single j 1) := by
  simpa [piSym2LEquivPi, -piSym2LEquiv_symm_mk] using piSym2LEquiv_symm_mk (Pi.basisFun R ι) Q i j

/-- Change the scalar ring of a quadratic map on `ι → R` to `ι → S`, preserving values on
standard basis vectors. -/
noncomputable def piBaseChange {R N : Type*} (S : Type*) [CommSemiring R] [CommSemiring S]
    [AddCommGroup N] [Module R N] [Module S N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticMap R (ι → R) N) : QuadraticMap S (ι → S) N :=
  piSym2LEquivPi _ _ _ <| (piSym2LEquivPi _ _ _).symm Q

@[simp] theorem piBaseChange_single {R N : Type*} (S : Type*) [CommSemiring R] [CommSemiring S]
    [AddCommGroup N] [Module R N] [Module S N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticMap R (ι → R) N) (i : ι) :
    piBaseChange S Q (Pi.single i 1) = Q (Pi.single i 1) := by
  simp [piBaseChange]

@[simp] theorem piBaseChange_single_add_single
    {R N : Type*} (S : Type*) [CommSemiring R] [CommSemiring S]
    [AddCommGroup N] [Module R N] [Module S N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticMap R (ι → R) N) (i j : ι) :
    piBaseChange S Q (Pi.single i 1 + Pi.single j 1) = Q (Pi.single i 1 + Pi.single j 1) := by
  simp [piBaseChange]
  simp [QuadraticMap.map_add']
  by_cases h : i = j <;> simp [h]

@[ext high] theorem ext_pi {R N ι : Type*}
    [CommSemiring R] [AddCommGroup N] [Module R N]
    [Finite ι] [DecidableEq ι]
    (Q₁ Q₂ : QuadraticMap R (ι → R) N)
    (single : ∀ i, Q₁ (Pi.single i 1) = Q₂ (Pi.single i 1))
    (add : ∀ i j, Q₁ (Pi.single i 1 + Pi.single j 1) = Q₂ (Pi.single i 1 + Pi.single j 1)) :
    Q₁ = Q₂ :=
  ext_basis (Pi.basisFun R ι) (by simpa) (by simpa)

theorem piBaseChange_piBaseChange {R S T N ι : Type*}
    [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [AddCommGroup N] [Module R N] [Module S N] [Module T N]
    [Fintype ι] [DecidableEq ι]
    (Q : QuadraticMap R (ι → R) N) :
    piBaseChange T (piBaseChange S Q) = piBaseChange T Q := by ext <;> simp

/-- Generalises `QuadraticMap.toBilin`. -/
noncomputable def toBilin' {R M N ι : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommGroup N] [Module R M] [Module R N]
    [LinearOrder ι] (Q : QuadraticMap R M N) (b : Module.Basis ι R M) : LinearMap.BilinMap R M N :=
  b.constr R fun i ↦ b.constr R fun j ↦ if i = j then Q (b i) else
    if i < j then polar' Q (b i) (b j) else 0

@[simp] theorem toBilin'_apply_same {R M N ι : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommGroup N] [Module R M] [Module R N]
    [LinearOrder ι] (Q : QuadraticMap R M N) (b : Module.Basis ι R M) (i : ι) :
    Q.toBilin' b (b i) (b i) = Q (b i) := by simp [toBilin']

@[simp] theorem toBilin'_apply_add_swap {R M N ι : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommGroup N] [Module R M] [Module R N]
    [LinearOrder ι] (Q : QuadraticMap R M N) (b : Module.Basis ι R M) (i j : ι) :
    Q.toBilin' b (b i) (b j) + Q.toBilin' b (b j) (b i) = polar' Q (b i) (b j) := by
  simp [toBilin']
  grind

theorem toQuadraticMap_toBilin' {R M N ι : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommGroup N] [Module R M] [Module R N]
    [LinearOrder ι] (Q : QuadraticMap R M N) (b : Module.Basis ι R M) :
    (Q.toBilin' b).toQuadraticMap = Q := by
  refine ext_basis_polar' b (by simp) (by simp)

section piBaseChange_larger

theorem piBaseChange_algebraMap {R S N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticMap R (ι → R) N) (x : ι → R) :
    Q.piBaseChange S (algebraMap R S <| x ·) = Q x := by
  change (Q.piBaseChange S).restrictScalars.comp (LinearMap.piMap fun _ ↦ Algebra.linearMap R S)
    x = Q x
  congr; ext <;> simp [-LinearMap.coe_piMap]

section posdef
variable {R S N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [FaithfulSMul R S]
  [AddCommGroup N] [PartialOrder N] [Module R N] [Module S N] [IsScalarTower R S N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Q : QuadraticMap R (ι → R) N} (hQ : (Q.piBaseChange S).PosDef)

theorem posDef_iff_piBaseChange : Q.PosDef ↔ (Q.piBaseChange S).PosDefOn
    (Set.univ.pi fun _ ↦ Set.range (algebraMap R S)) := by
  rw [PosDef, posDefOn_def]
  simp_rw [← Set.range_piMap, Set.forall_mem_range]
  simp [← (FaithfulSMul.algebraMap_injective R S).comp_left.ne_iff,
    ← piBaseChange_algebraMap (R := R) (S := S)]
  rfl

end posdef

end piBaseChange_larger

section piBaseChange_smaller

theorem piBaseChange_eq_algebraMap {R S N : Type*} [CommSemiring R] [CommSemiring S] [Algebra S R]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower S R N]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticMap R (ι → R) N) (x : ι → S) :
    Q.piBaseChange S x = Q (algebraMap S R ∘ x) := by
  change Q.piBaseChange S x = (Q.restrictScalars (S := S)).comp
    (LinearMap.piMap fun _ ↦ Algebra.linearMap S R) x
  congr; ext <;> simp [-LinearMap.coe_piMap]

section posdef
variable {R S N : Type*} [CommSemiring R] [CommSemiring S] [Algebra S R] [FaithfulSMul S R]
  [AddCommGroup N] [PartialOrder N] [Module R N] [Module S N] [IsScalarTower S R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Q : QuadraticMap R (ι → R) N} (hQ : (Q.piBaseChange S).PosDef)
  {x : ι → R} (hx : ∀ i, x i ∈ Set.range (algebraMap S R))

theorem posDef_piBaseChange_iff : (Q.piBaseChange S).PosDef ↔
    ∀ x, (∀ i, x i ∈ Set.range (algebraMap S R)) → x ≠ 0 → 0 < Q x := by
  rw [PosDef]
  simp_rw [← Set.mem_univ_pi, ← Set.range_piMap, Set.forall_mem_range]
  simp [← (FaithfulSMul.algebraMap_injective S R).comp_left.ne_iff, piBaseChange_eq_algebraMap]
  rfl

include hQ hx

theorem PosDef.piBaseChange_pos_of_ne_zero (hx0 : x ≠ 0) : 0 < Q x :=
  posDef_piBaseChange_iff.mp hQ _ hx hx0

theorem PosDef.piBaseChange_le_zero_iff : Q x ≤ 0 ↔ x = 0 := by
  grind [piBaseChange_pos_of_ne_zero]

end posdef

end piBaseChange_smaller

end QuadraticMap

open QuadraticMap

namespace QuadraticForm

/-- Base change of a quadratic form on `ι → R` along `R →+* A`. -/
noncomputable def piBaseChange {R : Type*} (A : Type*) [CommSemiring R] [CommRing A] [Algebra R A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticForm R (ι → R)) : QuadraticForm A (ι → A) :=
  Algebra.linearMap R A |>.compQuadraticMap Q |>.piBaseChange A

@[simp] theorem piBaseChange_single {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticForm R (ι → R)) (i : ι) :
    piBaseChange A Q (Pi.single i 1) = algebraMap R A (Q (Pi.single i 1)) := by
  simp [piBaseChange]

@[simp] theorem piBaseChange_single_add_single
    {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticForm R (ι → R)) (i j : ι) :
    piBaseChange A Q (Pi.single i 1 + Pi.single j 1) =
    algebraMap R A (Q (Pi.single i 1 + Pi.single j 1)) := by
  simp [piBaseChange]

@[simp] theorem piBaseChange_algebraMap {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticForm R (ι → R)) (x : ι → R) :
    Q.piBaseChange A (algebraMap R A <| x ·) = algebraMap R A (Q x) := by
  change ((Q.piBaseChange A).restrictScalars (S := R)).comp
      (.piMap (fun _ ↦ Algebra.linearMap R A)) x =
    (Algebra.linearMap R A).compQuadraticMap Q x
  congr 1
  ext <;> simp [-LinearMap.coe_piMap]

@[simp] theorem piBaseChange_int_coe {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (Q : QuadraticForm ℤ (n → ℤ)) (x : n → ℤ) :
    Q.piBaseChange R (x ·) = Q x := by
  simpa using Q.piBaseChange_algebraMap (A := R) x

@[simp] theorem piBaseChange_rat_coe {F n : Type*} [Field F] [Algebra ℚ F]
    [Fintype n] [DecidableEq n] (Q : QuadraticForm ℚ (n → ℚ)) (x : n → ℚ) :
    Q.piBaseChange F (x ·) = Q x := by
  simpa using Q.piBaseChange_algebraMap (A := F) x

@[simp] theorem piBaseChange_rat_coe_comp {F n : Type*} [Field F] [Algebra ℚ F]
    [Fintype n] [DecidableEq n] (Q : QuadraticForm ℚ (n → ℚ)) (x : n → ℚ) :
    Q.piBaseChange F (Rat.cast ∘ x) = Q x := piBaseChange_rat_coe Q x

@[simp] theorem polar_piBaseChange_algebraMap
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticForm R (ι → R)) (x y : ι → R) :
    polar (Q.piBaseChange A) (algebraMap R A <| x ·) (algebraMap R A <| y ·) =
      algebraMap R A (polar Q x y) := by
  simp [polar, ← piBaseChange_algebraMap]
  rfl

@[simp] theorem piBaseChange_piBaseChange (R S A : Type*)
    [CommRing R] [CommRing S] [CommRing A]
    [Algebra S A] [Algebra R S] [Algebra R A] [IsScalarTower R S A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticForm R (ι → R)) :
    (Q.piBaseChange S).piBaseChange A = Q.piBaseChange A := by
  ext <;> simp [IsScalarTower.algebraMap_apply R S A]

theorem toMatrix₂'_polarBilin_piBaseChange_eq_map {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QuadraticForm R (ι → R)) :
    (polarBilin (Q.piBaseChange A)).toMatrix₂' A =
      (Q.polarBilin.toMatrix₂' R).map (algebraMap R A) := by
  ext i j
  simp [← polar_piBaseChange_algebraMap]
  congr 1 <;> grind

end QuadraticForm

/-- Generalises `LinearMap.BilinMap.toQuadraticMap_surjective`. -/
theorem LinearMap.BilinMap.toQuadraticMap_surjective' {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommGroup N] [Module R M] [Module.Free R M] [Module R N] :
    (LinearMap.BilinMap.toQuadraticMap : _ → QuadraticMap R M N).Surjective := fun Q ↦ by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis R M
  obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  exact ⟨_, toQuadraticMap_toBilin' Q b⟩

namespace Matrix

theorem piBaseChange_toQuadraticForm
    {R S n : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    [Fintype n] [DecidableEq n] (M : Matrix n n R) :
    M.toQuadraticForm.piBaseChange S = (M.map (algebraMap R S)).toQuadraticForm := by
  ext : 1 <;> simp

theorem piBaseChange_toQuadraticForm'
    {R S n : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype n] [DecidableEq n] (M : Matrix n n R) :
    QuadraticForm.piBaseChange S M.toQuadraticForm' =
      (M.map (algebraMap R S)).toQuadraticForm' := by
  simp_rw [toQuadraticForm'_eq_toQuadraticForm, piBaseChange_toQuadraticForm]

end Matrix

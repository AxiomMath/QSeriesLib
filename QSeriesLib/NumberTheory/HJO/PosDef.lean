module

import QSeriesLib.Algebra.BigOperators.Group.Finset.Defs
import QSeriesLib.Data.Fin.Tuple.Basic
import QSeriesLib.Data.Sigma.Basic
import QSeriesLib.LinearAlgebra.Pi
public import QSeriesLib.NumberTheory.HJO.Defs
import QSeriesLib.NumberTheory.NumericalSemigroup.Meta
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Std.Tactic.BVDecide.Normalize.Prop

/-! # Positive Definiteness of HJO.Q -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Finset Matrix NumericalSemigroup QuadraticMap QuadraticForm

namespace HJO

/-- A pointwise lower bound on `U a b` used to prove positive definiteness of `Q`. -/
def uModified (a b : ℕ) (n : ℤ) : ℤ :=
  if a + b ≤ n then 0 else if max a b ≤ n then -1 else if n = 0 ∧ 0 < min a b then 1 else 0

theorem uModified_le_U {a b : ℕ} : uModified a b ≤ U a b := fun n ↦ by
  rw [← uFast_eq_U, uModified, uFast]
  grind

/-- The quadratic form built from `uModified` instead of `U`, serving as a lower bound for `Q`. -/
def qModified (G : Finset ℕ) (a b : ℕ) : QuadraticForm ℤ (G → ℤ) :=
  (of fun i j : G ↦ uModified a b (j - i)).toQuadraticForm

/-- The quadratic form `x^2` -/
def q1 : QuadraticForm ℤ (Fin 1 → ℤ) := !![1].toQuadraticForm

/-- The quadratic form `x^2 + y^2 + z^2 - xz - yz` -/
def q3011 : QuadraticForm ℤ (Fin 3 → ℤ) := !![1, 0, -1; 0, 1, -1; 0, 0, 1].toQuadraticForm

/-- The quadratic form `x^2 + y^2 + z^2 - xz` -/
def q3001 : QuadraticForm ℤ (Fin 3 → ℤ) := !![1, 0, -1; 0, 1, 0; 0, 0, 1].toQuadraticForm

/-- The quadratic form `a^2 + b^2 + ... - ab - bc - ...`. -/
def qConsec (k : ℕ) : QuadraticForm ℤ (Fin k → ℤ) :=
  Matrix.toQuadraticForm <| .of fun i j ↦
    (if i = j then 1 else 0) + (if i.val + 1 = j.val then -1 else 0)

@[simp] theorem q1_apply (x : ℤ) : q1 ![x] = x ^ 2 := by
  simp [q1, toQuadraticForm_eq_sum_sum, _root_.sq]

@[simp] theorem q3011_apply (x y z : ℤ) :
    q3011 ![x, y, z] = x ^ 2 + y ^ 2 + z ^ 2 - x * z - y * z := by
  simp_rw [q3011, toQuadraticForm_eq_sum_sum, Fin.sum_univ_three]
  simp; ring

@[simp] theorem q3001_apply (x y z : ℤ) :
    q3001 ![x, y, z] = x ^ 2 + y ^ 2 + z ^ 2 - x * z := by
  simp_rw [q3001, toQuadraticForm_eq_sum_sum, Fin.sum_univ_three]
  simp; ring

@[simp] theorem qConsec_succ_apply (k : ℕ) (x : Fin (k + 1) → ℤ) :
    qConsec (k + 1) x = ∑ i, x i ^ 2 - ∑ i : Fin k, x i.castSucc * x i.succ := by
  rw [qConsec, toQuadraticForm_eq_sum_sum, ← sum_product', univ_product_univ]
  simp_rw [of_apply, add_mul, ite_mul, zero_mul, sum_add_distrib, ← sum_filter]
  rw [sum_diagonal, Fin.sum_superdiagonal]
  simp [_root_.sq, ← sub_eq_add_neg]

@[grind .] theorem posDef_q1 : q1.PosDef := .diagonal (v := ![(1 : ℤ)]) (by simp)

@[grind .] theorem posDef_q3011 : q3011.PosDef := by
  have key : 4 • q3011 = (diagonal ![1, 1, 2]).toQuadraticForm.comp
      !![2, 0, -1; 0, 2, -1; 0, 0, 1].mulVecLin := by
    simpa [QuadraticMap.ext_iff, (Fin.consEquiv _).surjective.forall, empty_eq,
      toQuadraticForm_diagonal_eq_sum, Fin.sum_univ_three] using fun _ _ _ ↦ by ring
  refine .of_smul_pos (c := 4) (by grind) <| key ▸ .comp (.diagonal (by decide)) ?_
  simp_rw [injective_iff_map_eq_zero, mulVecLin_apply]
  exact fun _ ↦ eq_zero_of_mulVec_eq_zero (by decide)

@[grind .] theorem posDef_q3001 : q3001.PosDef := by
  have key : 4 • q3001 = (diagonal ![1, 4, 3]).toQuadraticForm.comp
      !![2, 0, -1; 0, 1, 0; 0, 0, 1].mulVecLin := by
    simpa [QuadraticMap.ext_iff, (Fin.consEquiv _).surjective.forall, empty_eq,
      toQuadraticForm_diagonal_eq_sum, Fin.sum_univ_three] using fun _ _ _ ↦ by ring
  refine .of_smul_pos (c := 4) (by grind) <| key ▸ .comp (.diagonal (by decide)) ?_
  simp_rw [injective_iff_map_eq_zero, mulVecLin_apply]
  exact fun _ ↦ eq_zero_of_mulVec_eq_zero (by decide)

@[grind .] theorem posDef_qConsec (k : ℕ) : (qConsec k).PosDef := by
  obtain _ | k := k
  · rw [← posDefOn_univ]
    exact .of_subsingleton _ _
  refine .of_smul_pos (c := 2) (by grind) <| ?_
  have key : (2 : ℤ) • qConsec (k + 1) = (diagonal (1 : Fin (k + 2) → ℤ)).toQuadraticForm.comp
      (Matrix.mulVecLin <| .of <| Fin.cons (Pi.single 0 1) <| Fin.cons (Pi.single (Fin.last k) 1)
        fun i ↦ (Pi.single i.castSucc 1 - Pi.single i.succ 1)) := by
    ext x
    rw [QuadraticMap.comp_apply, toQuadraticForm_diagonal_eq_sum,
      Fin.sum_univ_succ, Fin.sum_univ_succ, QuadraticMap.smul_apply, qConsec_succ_apply,
      smul_sub, two_smul]
    nth_rw 1 [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp [mulVec_eq_sum, Pi.single_apply, mul_sub, sub_sq, sum_add_distrib, sum_sub_distrib,
      mul_sum, mul_assoc]
    abel
  rw [key]
  refine .comp (.diagonal (by simp)) ?_
  simp_rw [injective_iff_map_eq_zero, mulVecLin_apply]
  rintro x hx
  ext i
  induction i using Fin.induction with
  | zero => simpa [mulVec_eq_sum, Pi.single_apply] using congr($hx 0)
  | succ i ih => simpa [mulVec_eq_sum, Pi.single_apply, mul_sub, ih] using congr($hx i.succ.succ)

namespace ThreeOne
open ThreeOne

/-- Forward direction of `indexEquiv`: projects `Fin (3k)` onto `Fin k`. -/
def partition (k : ℕ) (i : Fin (3 * k)) : Fin k :=
  if h1 : i < k then ⟨i, h1⟩
  else if h2 : i + 1 < 2 * k then ⟨i - k + 1, by omega⟩
  else if h3 : i + 1 = 2 * k then ⟨0, by omega⟩
  else ⟨i - 2 * k, by omega⟩

example : partition 3 = ![0, 1, 2, 1, 2, 0, 0, 1, 2] := by decide

/-- Inverse direction of `indexEquiv`: embeds `Fin k × Fin 3` into `Fin (3k)`. -/
def invPartition (k : ℕ) (i : Fin k) : Fin 3 → Fin (3 * k) :=
  ![⟨i, by omega⟩,
    if h : i.val = 0 then ⟨2 * k - 1, by omega⟩ else ⟨k + i - 1, by omega⟩,
    ⟨2 * k + i, by omega⟩]

example : invPartition 3 = ![![0, 5, 6], ![1, 3, 7], ![2, 4, 8]] := by decide

/-- Equivalence `Fin (3k) ≃ Fin k × Fin 3` that decomposes the quadratic form into
3-dimensional blocks for the `(3, 3k+1)` case. -/
@[simps! apply symm_apply]
def indexEquiv (k : ℕ) : Fin (3 * k) ≃ Fin k × Fin 3 where
  toFun i := (partition k i, i.divNat)
  invFun p := invPartition k p.1 p.2
  left_inv i := by
    obtain _ | k := k
    · decide +revert
    ext
    dsimp [partition, invPartition]
    by_cases h1 : i < k + 1
    · simp_rw [show i.divNat = 0 by ext; simp [h1], dif_pos h1]
      simp
    by_cases h2 : i < 2 * (k + 1)
    · rw [show i.divNat = 1 by ext; simp [Nat.div_eq_iff]; omega]
      split_ifs <;> simp <;> grind
    rw [show i.divNat = 2 by ext; simp [Nat.div_eq_iff]; omega]
    split_ifs <;> simp <;> grind
  right_inv p := by
    obtain ⟨i, j⟩ := p
    have h0k : 0 < k := i.1.zero_le.trans_lt i.2
    dsimp [partition, invPartition]
    fin_cases j <;> simp [Fin.ext_iff, Nat.div_eq_iff h0k] <;> grind

@[simp] theorem invPartition_eq_iff {k : ℕ} (i₁ i₂ : Fin k) (j₁ j₂ : Fin 3) :
    invPartition k i₁ j₁ = invPartition k i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  change (indexEquiv k).symm (i₁, j₁) = (indexEquiv k).symm (i₂, j₂) ↔ _
  simp [-indexEquiv_symm_apply]

@[simp] theorem partition_invPartition {k : ℕ} (i : Fin k) (j : Fin 3) :
    partition k (invPartition k i j) = i :=
  congr($((indexEquiv k).apply_symm_apply (i, j)).1)

@[simp] theorem divNat_invPartition {k : ℕ} (i : Fin k) (j : Fin 3) :
    (invPartition k i j).divNat = j :=
  congr($((indexEquiv k).apply_symm_apply (i, j)).2)

/-- The comparison quadratic form for the `(3, 3k+1)` case: a direct sum of `q3001` (for block 0)
and `q3011` (for blocks 1 through `k-1`), reindexed via `indexEquiv`. -/
def qCompare (k : ℕ) : QuadraticForm ℤ (Fin (3 * k) → ℤ) :=
  .comp (.pi fun i ↦ if i.val = 0 then q3001 else q3011)
    (LinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ) (indexEquiv k) ≪≫ₗ .curry _ _ _ _).toLinearMap

theorem posDef_qCompare (k : ℕ) : (qCompare k).PosDef :=
  .comp_equiv (posDef_pi_iff.mpr <| by grind) _

theorem uModified_eq_zero_of {k : ℕ} (i j : Fin (3 * k))
    (h : partition k i ≠ partition k j) :
    uModified 3 (3 * k + 1) (toGaps k j - toGaps k i) = 0 := by
  unfold toGaps partition uModified at *
  grind

/-- The embedding of the `b`-th 3-element block into `Fin (3k)`. -/
@[simps] def invPartitionEmbedding {k : ℕ} (b : Fin k) : Fin 3 ↪ Fin (3 * k) where
  toFun := invPartition k b
  inj' _ := by simp

theorem invPartition_injective {k : ℕ} (b : Fin k) :
    (invPartition k b).Injective := (invPartitionEmbedding b).injective

theorem filter_partition {k : ℕ} (b : Fin k) :
    ({i ∈ {p : Fin (3 * k) × Fin (3 * k) | partition k p.1 = partition k p.2}
      | partition k i.1 = b} : Finset _) =
    univ.map (invPartitionEmbedding b) ×ˢ univ.map (invPartitionEmbedding b) := by
  simp [Finset.ext_iff, (indexEquiv k).symm.surjective.forall]
  grind

theorem uModified_toGaps_invPartition {k : ℕ} (b : Fin k) (i j : Fin 3) :
    uModified 3 (3 * k + 1)
      (toGaps k (invPartition k b j) - toGaps k (invPartition k b i)) =
    if b.val = 0 then ![![1, 0, -1], ![0, 1, 0], ![0, 0, 1]] i j
      else ![![1, 0, -1], ![0, 1, -1], ![0, 0, 1]] i j := by
  unfold uModified toGaps invPartition
  fin_cases i <;> fin_cases j <;> simp <;> grind

theorem qModified_comp_eq_qCompare (k : ℕ) :
    (qModified (finspan {3, 3 * k + 1}).gaps 3 (3 * k + 1)).comp
      (LinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ) (gapsEquiv k)) =
    qCompare k := by
  rw [qModified, Matrix.comp_piCongr_toQuadraticForm]
  ext x
  simp_rw [toQuadraticForm_eq_sum_sum, ← Fintype.sum_prod_type', submatrix_apply, of_apply]
  rw [← sum_subset (s₁ := {p | partition k p.1 = partition k p.2}) (by simp)
      (by simp +contextual [uModified_eq_zero_of]),
    ← sum_fiberwise_of_maps_to (t := univ) (by simp) (g := (partition k ·.1)),
    qCompare, QuadraticMap.comp_apply, pi_apply]
  refine sum_congr rfl fun b _ ↦ ?_
  simp_rw [filter_partition, sum_product, sum_map]
  simp_rw [DFunLike.ite_apply, q3001, q3011, toQuadraticForm_eq_sum_sum]
  simp [Equiv.piCongrLeft_apply, uModified_toGaps_invPartition]

theorem posDefOn_Q_Ici_zero (k : ℕ) :
    (Q 3 (3 * k + 1)).PosDefOn (.Ici 0) := by
  refine .mono (Q₁ := qModified (finspan {3, 3 * k + 1}).gaps 3 (3 * k + 1)) ?_
    (toQuadraticForm_mono_on_Ici_zero fun _ _ ↦ uModified_le_U ..)
  refine .of_comp_equiv_preimage (LinearEquiv.piCongrLeft _ _ (gapsEquiv k)) ?_
  rw [qModified_comp_eq_qCompare]
  exact (posDef_qCompare k).posDefOn _

theorem posDefOn_Q_cone (k : ℕ) :
    (Q 3 (3 * k + 1)).PosDefOn (cone 3 (3 * k + 1)) :=
  (posDefOn_Q_Ici_zero k).subset (cone'_subset_Ici_zero ..)

end ThreeOne

namespace ThreeTwo
open ThreeTwo

/-- Forward direction of `indexEquiv`: projects `Fin (3k+1)` onto `Fin (k+1)`. -/
@[grind] def partition (k : ℕ) (i : Fin (3 * k + 1)) : Fin (k + 1) :=
  if h : i < k then ⟨i + 1, by grind⟩
  else if h : i < 2 * k then ⟨i + 1 - k, by grind⟩
  else ⟨i - 2 * k, by grind⟩

example : partition 3 = ![1, 2, 3, 1, 2, 3, 0, 1, 2, 3] := by decide

/-- Block sizes: block 0 has size 1, blocks 1..k have size 3. -/
def invLength {k : ℕ} : Fin (k + 1) → ℕ := Fin.cons 1 3

@[grind =] theorem invLength_apply {k : ℕ} (i : Fin (k + 1)) :
    invLength i = if i.val = 0 then 1 else 3 := by
  obtain ⟨_ | i, _⟩ := i <;> simp [invLength, Fin.cons]

@[simp] theorem invLength_zero (k : ℕ) : invLength (0 : Fin (k + 1)) = 1 := rfl
@[simp] theorem invLength_succ {k : ℕ} (b : Fin k) : invLength b.succ = 3 := rfl

/-- Index within a block for the `(3, 3k+2)` decomposition. -/
@[grind] def partitionIndex (k : ℕ) (i : Fin (3 * k + 1)) : Fin (invLength (partition k i)) :=
  if h : i < k ∨ i = 2 * k then ⟨0, by grind⟩
  else if h : i < 2 * k then ⟨1, by grind⟩
  else ⟨2, by grind⟩

/-- Inverse direction of `indexEquiv`: embeds block elements into `Fin (3k+1)`. -/
@[grind] def invPartition (k : ℕ) : (i : Fin (k + 1)) → Fin (invLength i) → Fin (3 * k + 1) :=
  Fin.cons ![⟨2 * k, by grind⟩] fun i ↦
    ![⟨i, by grind⟩, ⟨i + k, by grind⟩, ⟨i + (2 * k + 1), by grind⟩]

example : invPartition 3 = Fin.cons ![6] ![![0, 3, 7], ![1, 4, 8], ![2, 5, 9]] := by decide

@[simp] theorem invPartition_zero (k : ℕ) : invPartition k 0 = ![⟨2 * k, by grind⟩] := rfl

@[ext high] protected theorem ext {k : ℕ} {p q : (i : Fin (k + 1)) × Fin (invLength i)}
    (fst : p.1 = q.1) (snd : p.2.val = q.2.val) : p = q := by ext <;> aesop

@[simp]
theorem partition_invPartition_partitionIndex (k : ℕ) (p : (i : Fin (k + 1)) × Fin (invLength i)) :
    ⟨partition k (invPartition k p.fst p.snd),
      partitionIndex k (invPartition k p.fst p.snd)⟩ = p := by
  obtain ⟨i, j⟩ := p
  ext <;> induction i using Fin.cases <;> fin_cases j
  <;> simp [invPartition, partition, partitionIndex] <;> grind

@[simp]
theorem partition_invPartition (k : ℕ) (p : (i : Fin (k + 1)) × Fin (invLength i)) :
    partition k (invPartition k p.fst p.snd) = p.1 := by
  conv_rhs => rw [← partition_invPartition_partitionIndex k p]

@[simp]
theorem val_partitionIndex_invPartition (k : ℕ) (p : (i : Fin (k + 1)) × Fin (invLength i)) :
    (partitionIndex k (invPartition k p.fst p.snd)).val = p.2.val := by
  conv_rhs => rw [← partition_invPartition_partitionIndex k p]

/-- Equivalence `Fin (3k+1) ≃ Σ i : Fin (k+1), Fin (invLength i)` that decomposes the quadratic
form into one 1-dimensional block and `k` 3-dimensional blocks for the `(3, 3k+2)` case. -/
@[simps! apply symm_apply]
def indexEquiv (k : ℕ) : Fin (3 * k + 1) ≃ (i : Fin (k + 1)) × Fin (invLength i) where
  toFun i := ⟨partition k i, partitionIndex k i⟩
  invFun p := invPartition k p.1 p.2
  left_inv := Function.RightInverse.leftInverse_of_card_le
    (α := (i : Fin (k + 1)) × Fin (invLength i))
    (β := Fin (3 * k + 1))
    (f := fun p ↦ invPartition k p.1 p.2)
    (g := fun i ↦ ⟨partition k i, partitionIndex k i⟩)
    (fun j ↦ partition_invPartition_partitionIndex k j)
    (by simp [Fin.sum_univ_succ, invLength]; grind)
  right_inv p := partition_invPartition_partitionIndex k p

@[simp] theorem invPartition_eq_iff {k : ℕ} (i₁ i₂ : Fin (k + 1))
    (j₁ : Fin (invLength i₁)) (j₂ : Fin (invLength i₂)) :
    invPartition k i₁ j₁ = invPartition k i₂ j₂ ↔ i₁ = i₂ ∧ j₁.val = j₂.val := by
  change (indexEquiv k).symm ⟨i₁, j₁⟩ = (indexEquiv k).symm ⟨i₂, j₂⟩ ↔ _
  simp [-indexEquiv_symm_apply, -Sigma.mk.injEq, ThreeTwo.ext_iff]

/-- The comparison quadratic form for the `(3, 3k+2)` case: `q1` for block 0
and `q3011` for blocks 1 through `k`, reindexed via `indexEquiv`. -/
def qCompare (k : ℕ) : QuadraticForm ℤ (Fin (3 * k + 1) → ℤ) :=
  .comp (.pi <| Fin.cons q1 fun _ ↦ q3011)
    (LinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ) (indexEquiv k) ≪≫ₗ .piCurry ℤ (fun _ _ ↦ ℤ)).toLinearMap

theorem posDef_qCompare (k : ℕ) : (qCompare k).PosDef :=
  .comp_equiv (posDef_pi_iff.mpr <| Fin.cons posDef_q1 fun _ ↦ posDef_q3011) _

theorem uModified_eq_zero_of {k : ℕ} (i j : Fin (3 * k + 1))
    (h : partition k i ≠ partition k j) :
    uModified 3 (3 * k + 2) (toGaps k j - toGaps k i) = 0 := by
  unfold toGaps partition uModified at *
  grind

/-- The embedding of the `b`-th block into `Fin (3k+1)`. -/
def invPartitionEmbedding {k : ℕ} (b : Fin (k + 1)) :
    Fin (invLength b) ↪ Fin (3 * k + 1) where
  toFun := invPartition k b
  inj' _ := by simp; simp [Fin.ext_iff]

@[simp] theorem coe_invPartitionEmbedding {k : ℕ} (b : Fin (k + 1)) :
    ⇑(invPartitionEmbedding b) = invPartition k b := rfl

theorem filter_partition {k : ℕ} (b : Fin (k + 1)) :
    ({i ∈ {p : Fin (3 * k + 1) × Fin (3 * k + 1) | partition k p.1 = partition k p.2}
      | partition k i.1 = b} : Finset _) =
    univ.map (invPartitionEmbedding b) ×ˢ univ.map (invPartitionEmbedding b) := by
  simp [Finset.ext_iff, (indexEquiv k).symm.surjective.forall]
  aesop

theorem uModified_zero {k : ℕ} : uModified 3 (3 * k + 2) 0 = 1 := by grind [uModified]

theorem uModified_toGaps_invPartition_succ {k : ℕ} (b : Fin k) (i j : Fin 3) :
    uModified 3 (3 * k + 2)
      (toGaps k (invPartition k b.succ j) - toGaps k (invPartition k b.succ i)) =
    !![1, 0, -1; 0, 1, -1; 0, 0, 1] i j := by
  unfold uModified toGaps invPartition
  fin_cases i <;> fin_cases j <;> simp <;> grind

theorem qModified_comp_eq_qCompare (k : ℕ) :
    (qModified (finspan {3, 3 * k + 2}).gaps 3 (3 * k + 2)).comp
      (LinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ) (gapsEquiv k)) =
    qCompare k := by
  rw [qModified, Matrix.comp_piCongr_toQuadraticForm]
  ext x
  simp_rw [toQuadraticForm_eq_sum_sum, ← Fintype.sum_prod_type', submatrix_apply, of_apply]
  rw [← sum_subset (s₁ := {p | partition k p.1 = partition k p.2}) (by simp)
      (by simp +contextual [uModified_eq_zero_of]),
    ← sum_fiberwise_of_maps_to (t := univ) (by simp) (g := (partition k ·.1)),
    qCompare, QuadraticMap.comp_apply, pi_apply]
  refine sum_congr rfl fun b _ ↦ ?_
  simp_rw [filter_partition, sum_product, sum_map]
  induction b using Fin.cases
  · simp_rw [Fin.cons_zero, coe_invPartitionEmbedding, q1, invLength_zero,
      toQuadraticForm_eq_sum_sum]
    simp [uModified_zero, Equiv.piCongrLeft_apply]
  · simp_rw [Fin.cons_succ, coe_invPartitionEmbedding, q3011, invLength_succ,
      toQuadraticForm_eq_sum_sum]
    simp [uModified_toGaps_invPartition_succ, Equiv.piCongrLeft_apply]

theorem posDefOn_Q_Ici_zero (k : ℕ) :
    (Q 3 (3 * k + 2)).PosDefOn (.Ici 0) := by
  refine .mono (Q₁ := qModified (finspan {3, 3 * k + 2}).gaps 3 (3 * k + 2)) ?_
    (toQuadraticForm_mono_on_Ici_zero fun _ _ ↦ uModified_le_U ..)
  refine .of_comp_equiv_preimage (LinearEquiv.piCongrLeft _ _ (gapsEquiv k)) ?_
  rw [qModified_comp_eq_qCompare]
  exact (posDef_qCompare k).posDefOn _

theorem posDefOn_Q_cone (k : ℕ) :
    (Q 3 (3 * k + 2)).PosDefOn (cone 3 (3 * k + 2)) :=
  (posDefOn_Q_Ici_zero k).subset (cone'_subset_Ici_zero ..)

end ThreeTwo

theorem posDefOn_Q_three_Ici_zero (b : ℕ) : (Q 3 b).PosDefOn (.Ici 0) := by
  rw [← Nat.div_add_mod b 3]
  have := Nat.mod_lt b (by grind : 0 < 3)
  interval_cases b % 3
  · rw [add_zero, Q, gaps_pair_mul]
    exact .of_subsingleton _ _
  · exact ThreeOne.posDefOn_Q_Ici_zero _
  · exact ThreeTwo.posDefOn_Q_Ici_zero _

theorem posDefOn_Q_three_cone (b : ℕ) : (Q 3 b).PosDefOn (cone 3 b) :=
  (posDefOn_Q_three_Ici_zero b).subset (cone'_subset_Ici_zero ..)

namespace FourFive

open NumericalSemigroup

/-- The enumeration of the gaps of `(4, 5)` in the order `[2, 7, 1, 6, 11, 3]`, so that the
minus terms are all consecutive here. -/
def reindex : Fin 6 ≃ (finspan {4, 5}).gaps where
  toFun := ![g%2, g%7, g%1, g%6, g%11, g%3]
  invFun p := ![4, 2, 0, 5, 0, 0, 3, 1, 0, 0, 0] ⟨p.1 % 11, by omega⟩
  left_inv := by decide
  right_inv := by decide

theorem qModified_comp_eq_qConsec :
    (qModified (finspan {4, 5}).gaps 4 5).comp (LinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ) reindex) =
    qConsec 6 := by
  ext x
  simp [qModified, toQuadraticForm_eq_sum_sum]
  simp [Fin.sum_univ_succ, uModified, reindex]
  ring

theorem posDefOn_Q_Ici_zero : (Q 4 5).PosDefOn (.Ici 0) := by
  refine .mono (Q₁ := qModified (finspan {4, 5}).gaps 4 5) ?_ <|
    toQuadraticForm_mono_on_Ici_zero fun _ _ ↦ uModified_le_U ..
  rw [← posDefOn_comp_equiv_preimage_iff _ (LinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ) reindex),
    qModified_comp_eq_qConsec]
  exact (posDef_qConsec 6).posDefOn _

theorem posDefOn_Q_cone : (Q 4 5).PosDefOn (cone 4 5) :=
  (posDefOn_Q_Ici_zero).subset (cone'_subset_Ici_zero ..)

end FourFive

end HJO

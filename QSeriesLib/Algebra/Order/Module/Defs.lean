module

public import Mathlib.Algebra.Order.Module.Defs

/-! # Ordered modules
-/

@[expose] public section

theorem smul_nonneg_iff_of_pos {α β : Type*}
    [Zero α] [Preorder α] [Zero β] [Preorder β] [SMulZeroClass α β]
    [PosSMulReflectLE α β] [PosSMulMono α β]
    {a : α} (ha : 0 < a) (b : β) : 0 ≤ a • b ↔ 0 ≤ b :=
  ⟨fun h ↦ le_of_smul_le_smul_left (by simpa) ha, smul_nonneg ha.le⟩

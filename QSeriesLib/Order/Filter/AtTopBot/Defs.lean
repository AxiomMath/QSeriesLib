module

public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite

/-! # `Filter.atTop` definitions
-/

@[expose] public section

open Filter

theorem upwards_mem_atTop {α : Type*} [Preorder α] {s : Set α} (hs : s ∈ atTop) :
    {x | ∀ y ≥ x, y ∈ s} ∈ atTop := by
  rw [atTop_eq_generate_Ici, mem_generate_iff] at hs ⊢
  obtain ⟨t, htb, htf, hts⟩ := hs
  refine ⟨t, htb, htf, fun x hx y hxy ↦ hts fun i hi ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := htb hi
  exact (hx _ hi).trans hxy

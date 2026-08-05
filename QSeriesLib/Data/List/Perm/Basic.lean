module

public import Aesop.BuiltinRules
public import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Prod
import Std.Tactic.BVDecide.Normalize.Prop

/-! # List permutations
-/

@[expose] public section

namespace List

theorem finite_of_subset_and_length_eq {α : Type*}
    {s : Set α} (hs : s.Finite) (n : ℕ) :
    {L : List α | (∀ x ∈ L, x ∈ s) ∧ L.length = n}.Finite := by
  rw [← Set.finite_coe_iff] at hs ⊢
  refine .of_injective (β := Fin n → s) (fun L i ↦ ⟨L.1.get (i.cast L.2.2.symm),
      L.2.1 _ <| List.get_mem _ _⟩) fun L₁ L₂ h ↦ Subtype.ext <|
    List.ext_get (L₁.2.2.trans L₂.2.2.symm) fun i hi _ ↦ congr($h ⟨i, L₁.2.2 ▸ hi⟩)

theorem finite_of_perm {α : Type*} (L : List α) :
    {L' | L.Perm L'}.Finite :=
  .subset (finite_of_subset_and_length_eq L.finite_toSet L.length) fun L' h ↦ by
    simp [h.mem_iff, h.length_eq]

end List

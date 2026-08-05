module

public import Mathlib.Logic.Function.Defs

/-! # Function definitions
-/

@[expose] public section

theorem Pi.map_def {ι : Sort*} {α β : ι → Sort*} (f : (i : ι) → α i → β i)
    (x : (i : ι) → α i) : Pi.map f x = fun i ↦ f i (x i) := rfl

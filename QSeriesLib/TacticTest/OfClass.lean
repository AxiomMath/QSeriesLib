module

import QSeriesLib.Tactic.OfClass
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Tests for `ofClass%`
-/

@[expose] public section

open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S] {f : R⟦X⟧ →+ S}

-- syntax error:
-- #check f.comp C

/-- info: f.comp ↑C : R →+ S-/
#guard_msgs in
#check f.comp (ofClass% C)

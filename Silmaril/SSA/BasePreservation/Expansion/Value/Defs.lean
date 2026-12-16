module

public import Silmaril.SSA.BasePreservation.Context.Thms

/-!
# A value-let expansion with a nonfunctional observation

New base S7 test for Neel Krishnaswami's *ssa-v2*.
Adapted from Silmaril's `ConcurrentSyntax` side-condition example.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.Expansion.Value

open Nom Ref SSA.Std

variable (N : Type) [DecidableEq N] [Infinite N] {Γ : Ctx sig}

abbrev bit : sig.Ty := .sum .unit .unit

/-- Left is always permitted. Right is also permitted if the test bit is right. -/
def test (v : Tm sig .pure Γ bit) : Assn (model N) (bit :: Γ) :=
  (Assn.eqTop (.inl .unit)).or (Assn.eq v (.inr .unit)).wk

def probe (v : Tm sig .pure Γ bit) : RTm (model N) Γ (.arr .unit) .reg :=
  .observe bit (test N v) (.app .stoup .unit)

/-- The inserted value binder always passes left to the probe. -/
def expanded : RTm (model N) [] (.arr .unit) .reg :=
  .let_ .unit (.let_ (.inl .unit) (probe N (.var .z)))

/-- Inline only the inner value binder. -/
def reduced : RTm (model N) [] (.arr .unit) .reg :=
  .let_ .unit (probe N (.inl .unit))

end SSA.BasePreservation.Expansion.Value

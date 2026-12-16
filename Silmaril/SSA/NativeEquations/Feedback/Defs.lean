module

public import Silmaril.SSA.NativeEquations.Words.Thms
public import Silmaril.SSA.NativeEquations.Uniformity

/-! # The strict uniformity square for a silent self-loop -/

@[expose] public section

namespace SSA.NativeEquations.Words

variable {P E : Type}

/-- Repeat forever with the same unit state. -/
def step : Tm (sig P E) .imp [.unit] (.sum .unit .unit) := .inr (.var .z)

/-- Change state once before entering the same loop. -/
def changed (fs : List (P ⊕ E)) : Tm (sig P E) .imp [] .unit :=
  .iter (.let_ .unit (calls fs)) step

open Silmaril.Isotope.LetIter

def nativeStep : LocallyNameless.Tm Empty (P ⊕ E) 1 := .inr (.bv 0)

def nativeChanged (fs : List (P ⊕ E)) : LocallyNameless.Tm Empty (P ⊕ E) 0 :=
  .iter (.let₁ .unit (nativeCalls fs)) nativeStep

end SSA.NativeEquations.Words

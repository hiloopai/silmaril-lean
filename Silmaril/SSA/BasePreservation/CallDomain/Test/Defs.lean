module

public import Silmaril.SSA.BasePreservation.CallDomain.Thms
public import Silmaril.SSA.BasePreservation.Coarse.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-! A caller whose frame admits only the unbound branch of its producer. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.CallDomain.Test

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape
open Coarse (Data)

abbrev flag : sig.Ty := .sum .unit .unit
abbrev args : Ctx sig := [flag]

/-- Return zero on the left, the pointer to the private witness on the right. -/
def select : Tm sig .pure (Addr :: args) Data :=
  .case (.var (.s .z)) (numT 0) (Weakening.ptr (.s .z))

variable (N : Type) [DecidableEq N] [Infinite N]

def post : Assn (model N) (Data :: Addr :: args) := (Assn.eqTop select).and .emp

/-- The right branch of the producer performs the coarse pointer observation. -/
def branch : RTm (model N) args (.arr Data) .reg :=
  .case (.var .z) (.app .stoup (numT 0)) (Coarse.issue N []).wk.wk

/-- Both producer inputs are inhabited. Only the empty frame at the left flag admits a call. -/
abbrev site : Site N where
  Γ := args
  A := Data
  l := .arr Data
  L := .arr Data .top .one
  P := .emp
  F := (Assn.eqTop (.inl .unit)).and .emp
  Q := post N
  c := branch N
  r := .app .stoup (.var .z)
  ε₀ := .detNb
  ε₁ := .detNb
  ε₂ := .none
  nb := trivial
  exactPre := fun _ _ h _ k => h.trans k.symm
  uniquePost := ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm,
    fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩

end SSA.BasePreservation.CallDomain.Test

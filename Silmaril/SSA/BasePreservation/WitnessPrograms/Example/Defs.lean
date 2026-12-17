module

public import Silmaril.SSA.BasePreservation.WitnessPrograms.Thms
public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Example.Thms

/-! # A witness address in the typed reply of a producer

Independent example for **Neel Krishnaswami**'s base *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.WitnessPrograms.Example
open Ref SSA.Std BaseStructure.Standard Escape
variable (N : Type) [DecidableEq N] [Infinite N]

/-- Inhale an address on the empty heap and return it. -/
def code : Parameters.Code N [] :=
  { Generation.Test.code N with c := .inhale Addr .emp (.app .stoup (.var .z)) }

/-- The caller has an address x. Allow any witness b distinct from x. -/
def input : Assn (model N) [Addr, Addr] := Assn.emp.and .fresh

/-- Observe b if the inhaled address y equals x, and y otherwise.
The observation consumes no heap. -/
def test : Assn (model N) [Addr, Addr, Addr, Addr] :=
  let hit : Assn (model N) [Addr, Addr, Addr] := .eqTop (.var (.s .z))
  ((hit.wk.and (.eqTop (.var (.s .z)))).or
    ((CallDomain.except .top hit).wk.and (.eqTop (.var .z)))).and .emp

def route : RTm (model N) [Addr, Addr, Addr] (.arr Addr) .reg :=
  .observe Addr (test N) (.app .stoup (.var .z))

/-- The comparison program uses both the hidden witness and the inhaled value. -/
def alternate : RTm (model N) [Addr, Addr] (.arr Addr) .reg := .inhale Addr .emp (route N)

/-- An exit that would additionally demand freshness for the witness. -/
def full : LTyR (model N) [Addr, Addr] (.arr Addr) :=
  .arr Addr (freshExit (returnedName N [Addr, Addr])) .one

end SSA.BasePreservation.WitnessPrograms.Example

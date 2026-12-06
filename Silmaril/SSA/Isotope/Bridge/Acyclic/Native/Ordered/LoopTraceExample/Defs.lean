module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopTrace.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopExample.Defs

/-! # Test assignments for the whole-loop `LoopExample` separations

The canonical `CObs` trace model of `LoopExample`'s signature at two test
assignments:
- `fModel`: the test is constantly `false` (`δf`);
- `cModel`: the test is true exactly at the input code `input 0` (`δc`), so
  the packet decides whether the loop continues.

Also the entry typing, the input environment `ρ₀` (`a = input 0`) and the
completed exchange `ev l` (`s_l(input 0) = unit`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample

open CategoryTheory
open LambdaSSA.Semantics.Categorical
open LetIter.Semantics.Categorical (InstructionModel ofTypeModel ofInstructionModel)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig testModel)

local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs Unit Sig))
local notation "MT" => ofTypeModel (CVal Unit Sig)

theorem entry_hasType : Tm.HasType Δa.toList (Morphism.CaseSSA.erase entry.1) N := .var rfl

/-- An input environment: the input `a` is the code `input 0`. -/
abbrev ρ₀ : ctxObj MT Δa.toList := (PUnit.unit, (LetCase.Structural.Finite.Stop.PureAtom.Code.input 0 : CVal Unit Sig N))

/-- The constantly-`false` test assignment. -/
abbrev δf : LetCase.Structural.Finite.Stop.PureAtom.Code Sig → Bool := fun _ => false

/-- The trace model at the constantly-`false` test. -/
@[reducible] noncomputable def fModel : InstructionModel JT MT Sig :=
  ofInstructionModel (CVal Unit Sig) (testModel δf)

/-- The test holds exactly at the input code `input 0`. -/
def δc : LetCase.Structural.Finite.Stop.PureAtom.Code Sig → Bool
  | .input 0 => true
  | _ => false

/-- The trace model at the test `δc`. -/
@[reducible] noncomputable def cModel : InstructionModel JT MT Sig :=
  ofInstructionModel (CVal Unit Sig) (testModel δc)

/-- The request `s_l` in the trace model. -/
abbrev req (l : Lv) (v : CVal Unit Sig N) : CObs Unit Sig (CVal Unit Sig N) :=
  Silmaril.Isotope.Semantics.InstructionModel.eval (testModel δc) (TSig.eprim false l : Sig) v

/-- One completed exchange: `s_l(input 0)` answered by `unit`. -/
abbrev ev (l : Lv) : LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit Sig :=
  ⟨(TSig.eprim false l : Sig), (LetCase.Structural.Finite.Stop.PureAtom.Code.input 0 : CVal Unit Sig N),
    (LetCase.Structural.Finite.Stop.PureAtom.Code.unit : CVal Unit Sig N)⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample

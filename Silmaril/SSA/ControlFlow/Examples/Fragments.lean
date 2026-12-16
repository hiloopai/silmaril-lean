module

public import Silmaril.SSA.ControlFlow.Examples.Defs
public import Silmaril.SSA.ControlFlow.Hoare.Defs

/-! Three native entry conventions for the same fragment interface.
The common boundary specifies which results escape. -/

@[expose] public section
namespace Silmaril.SSA.ControlFlow.Examples
open Silmaril.Logic.Hoare.Fragment

abbrev Input := Bool × Word × Word

def selected (a : Input) : Word := if a.1 then a.2.1 else a.2.2

abbrev Program (X : Type) := Kernel.program (fun A : Type => A) X

variable {X : Type} (route : Word → Word ⊕ X)

def fromPC : (Program X).Code Input Word :=
  (Window.ofDriver selectPC (fun out => route (out.2 .result))).fragment
    (F := fun A : Type => A) (fun a : Input => ⟨.inl (16, registers a.1 a.2.1 a.2.2), trivial⟩)

def fromSSA : (Program X).Code Input Word where
  run a :=
    let d := Native.mlir selectSSA eval (inputs a.1 a.2.1 a.2.2)
    (Window.ofDriver d (fun env => route (env.get .here))).behavior ⟨.inl none, trivial⟩

def fromRTL : (Program X).Code Input Word where
  run a :=
    let σ := registers a.1 a.2.1 a.2.2
    match selectRTL.entry.exec model (fun k v s => some (k, v, s)) σ with
    | none => .trap
    | some j =>
      (Window.ofDriver (Native.rtl selectRTL model) (fun out => route out.2.1)).behavior
        ⟨.inl j, trivial⟩

end Silmaril.SSA.ControlFlow.Examples

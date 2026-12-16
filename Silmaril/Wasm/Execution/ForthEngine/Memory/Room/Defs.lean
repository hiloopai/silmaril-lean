module

public import Silmaril.Wasm.Execution.ForthEngine.Room.Defs
public import Silmaril.Wasm.Execution.Core.Step

/-! # The slot expression in a space check -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory

open Core

/-- An evaluation of the slot index can be skipped on the way to any
irreducible endpoint. The slot expression runs in the original store
and frame, even when the growth arm evaluates it a second time. -/
def NeedInv {H : Type} (P : Numerics.Profile) (host : HostSemantics H)
    (s : Store H) (f : Frame) (need : Expr) (i : Cell) : Prop :=
  ∀ (vs : List Val) (rest : List Admin) (z : Config H), (∀ d, ¬ Step P host z d) →
    Steps P host ⟨s, f, vals vs ++ expression need ++ rest⟩ z →
    Steps P host ⟨s, f, vals (vs ++ [.i32 i]) ++ rest⟩ z

end Silmaril.Wasm.Execution.ForthEngine.Memory

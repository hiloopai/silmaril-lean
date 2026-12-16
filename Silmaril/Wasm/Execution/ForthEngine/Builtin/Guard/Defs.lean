module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Defs
public import Silmaril.Wasm.Execution.Core.Step

/-! # Wasm guards that can update the store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard

open Core Numerics

/-- Every finite execution to an irreducible configuration factors through a
permitted store and i32 condition. Conversely, every such continuation is
realizable. The guard preserves the frame. This says nothing about divergence. -/
def Spec {H : Type} (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (cond : Expr) (rel : Store H → Cell → Prop) : Prop :=
  ∀ (rest : List Admin) (z : Config H), (∀ q, ¬ Core.Step P host z q) →
    (Steps P host ⟨s, f, expression cond ++ rest⟩ z ↔
      ∃ u v, rel u v ∧ Steps P host ⟨u, f, constI32 v :: rest⟩ z)

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard

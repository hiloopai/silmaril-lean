module

public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs

/-! # Finite endpoints of structured Core code -/

@[expose] public section
namespace Silmaril.Wasm.Execution.Core.Inversion.Structured

open Numerics

variable {H : Type}

/-- A classification of all finite non-stepping endpoints. It imposes no
termination requirement. The predicate may track the frame and the store. -/
def AtRest (P : Profile) (host : HostSemantics H) (src : Config H) (Q : Config H → Prop) : Prop :=
  ∀ d, Steps P host src d → (∀ c, ¬ Step P host d c) → Q d

/-- A condition for a guard that leaves one i32. Different outcomes may
change the store and locals and select different arms. -/
def Guard (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame) (cond : Expr) : Prop :=
  AtRest P host ⟨s, f, expression cond⟩ (fun d => ∃ k, d.code = vals [.i32 k])

end Silmaril.Wasm.Execution.Core.Inversion.Structured

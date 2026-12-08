module
public import Silmaril.Wasm.V1.SOS.MutationClassification.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerPolicy
open Silmaril.Wasm.Execution.Core
abbrev NativeResult := HostTransport.NativeResult
abbrev Replies := NativeResult → Store Unit → Prop

/-- Exact pointwise target adequacy only at the actual allocated caller host call. -/
structure Adequate (host : HostSemantics Unit) (R : Replies) (D : Prop) : Prop where
  returned : ∀ t r, host () CallerTransport.store [] (.returned t r) ↔ ∃ q, R q t ∧ r = q.toCore
  diverged : host () CallerTransport.store [] .diverged ↔ D

inductive Phase where
  | start | invoke | call | host
  | label (s : Store Unit) (r : NativeResult)
  | frame (s : Store Unit) (r : NativeResult)
  | done (s : Store Unit) (r : NativeResult)

def config : Phase → Config Unit
  | .start => CallerTransport.entry
  | .invoke => CallerTransport.config .invoke
  | .call => CallerTransport.config .call
  | .host => CallerTransport.config .host
  | .label s r => ⟨s, CallerTransport.frame, [.frame 0 CallerTransport.frame [.label 0 [] r.toCore.toAdmin]]⟩
  | .frame s r => ⟨s, CallerTransport.frame, [.frame 0 CallerTransport.frame r.toCore.toAdmin]⟩
  | .done s r => ⟨s, CallerTransport.frame, r.toCore.toAdmin⟩

def rank : Phase → Nat
  | .start => 6 | .invoke => 5 | .call => 4 | .host => 3
  | .label _ _ => 2 | .frame _ _ => 1 | .done _ _ => 0

def Admitted (R : Replies) : Phase → Prop
  | .label s r | .frame s r => R r s
  | .done s r => R r s ∧ CallerStart.VoidResult r
  | _ => True
end Silmaril.Wasm.V1.SOS.CallerPolicy

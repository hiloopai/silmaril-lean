module
public import Silmaril.Wasm.V1.SOS.HostMutation.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerPolicy
open Silmaril.Wasm.Execution.Core
abbrev NativeResult := HostTransport.NativeResult
abbrev Replies := NativeResult → Store Unit → Prop

/-- Exact pointwise target adequacy only at the actual allocated caller host call. -/
structure Adequate (host : HostSemantics Unit) (R : Replies) (D : Prop) : Prop where
  returned : ∀ t r, host () CallerTransport.store [] (.returned t r) ↔ ∃ q, R q t ∧ r = q.toCore
  diverged : host () CallerTransport.store [] .diverged ↔ D

abbrev NativeReplies := NativeResult → V1.Execution.Store Unit → Prop

structure NativeAdequate (host : V1.Execution.HostSemantics Unit) (N : NativeReplies) (D : Prop) : Prop where
  returned : ∀ t r, host () CallerTransport.prepared.store [] (.returned t r) ↔ N r t
  diverged : host () CallerTransport.prepared.store [] .diverged ↔ D

/-- Exactly the existing adapter projection, not raw cross-language equality. -/
def StoreRel (n : V1.Execution.Store Unit) (c : Store Unit) : Prop :=
  Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase c = (n.mapCode V1.Func.toLime).toCore

/-- Reverse pointwise post-store adequacy is separate from asymmetric compatibility. -/
def ReplySound (R : Replies) (N : NativeReplies) : Prop :=
  ∀ r t, R r t → ∃ n, N r n ∧ StoreRel n t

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
def unchangedReplies (Q : NativeResult → Prop) : Replies := fun r t => Q r ∧ t = CallerTransport.store
def unchangedNative (Q : NativeResult → Prop) : NativeReplies := fun r t => Q r ∧ t = CallerTransport.prepared.store

def addedReplies (A : Prop) : Replies := fun r t => A ∧ r = .trap ∧ t = HostMutation.coreChange CallerTransport.store
def addedNative (A : Prop) : NativeReplies := fun r t => A ∧ r = .trap ∧ t = HostMutation.after

def mixedRuntime {Code : Type} (D : Prop) : Silmaril.Wasm.Execution.Runtime.HostSemantics Code Unit :=
  fun f s args out => HostTransport.runtimeHost (fun r => r = .trap) D f s args out ∨
    HostMutation.runtimeHost True D f s args out

def mixedCore (D : Prop) : HostSemantics Unit :=
  fun f s args out => HostTransport.coreHost (fun r => r = .trap) D f s args out ∨
    HostMutation.coreHost True D f s args out

def mixedReplies : Replies := fun r t => r = .trap ∧ (t = CallerTransport.store ∨ t = HostMutation.coreChange CallerTransport.store)
def mixedNative : NativeReplies := fun r t => r = .trap ∧ (t = CallerTransport.prepared.store ∨ t = HostMutation.after)
end Silmaril.Wasm.V1.SOS.CallerPolicy

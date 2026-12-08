module
public import Silmaril.Wasm.V1.SOS.HostTransport.Thms
public import Silmaril.Wasm.V1.SOS.CallerStart.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerTransport
open Silmaril.Wasm.Execution.Core
open HostTransport (NativeResult runtimeHost coreHost)

def source : Silmaril.Wasm.Module := CallerStart.sourceModule.toLime.toCore
def prepared : V1.Execution.Prepared Unit := CallerStart.prepared HostTransport.nativeStore ⟨0⟩
def store : Store Unit := (prepared.store.mapCode V1.Func.toLime).toCore
def frame : Frame := (CallerStart.outer HostTransport.nativeStore ⟨0⟩).toCore

def wrap (code : List Admin) : Config Unit := ⟨store, frame, [.frame 0 frame [.label 0 [] code]]⟩
inductive Phase where
  | start | invoke | call | host | label (r : NativeResult) | frame (r : NativeResult) | done (r : NativeResult)

def config : Phase → Config Unit
  | .start => ⟨store, frame, [.plain (.call ⟨1⟩)]⟩
  | .invoke => ⟨store, frame, [.ref (.func 1), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]⟩
  | .call => wrap [.plain (.call ⟨0⟩)]
  | .host => wrap (HostTransport.callout store frame).code
  | .label r => wrap r.toCore.toAdmin
  | .frame r => ⟨store, frame, [.frame 0 frame r.toCore.toAdmin]⟩
  | .done r => ⟨store, frame, r.toCore.toAdmin⟩

abbrev entry := config .start

def rank : Phase → Nat
  | .start => 6 | .invoke => 5 | .call => 4 | .host => 3
  | .label _ => 2 | .frame _ => 1 | .done _ => 0

def Admitted (R : NativeResult → Prop) : Phase → Prop
  | .label r | .frame r => R r
  | .done r => R r ∧ CallerStart.VoidResult r
  | _ => True
end Silmaril.Wasm.V1.SOS.CallerTransport

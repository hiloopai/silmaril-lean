module
public import Silmaril.Wasm.V1.SOS.HostMutation.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.MutationClassification
open Silmaril.Wasm.Execution.Core

def after : Store Unit := HostMutation.coreChange CallerTransport.store

inductive Phase where
  | start | invoke | call | host | label | frame | done

def config : Phase → Config Unit
  | .start => CallerTransport.entry
  | .invoke => CallerTransport.config .invoke
  | .call => CallerTransport.config .call
  | .host => CallerTransport.config .host
  | .label => ⟨after, CallerTransport.frame,
      [.frame 0 CallerTransport.frame [.label 0 [] [.trap]]]⟩
  | .frame => ⟨after, CallerTransport.frame, [.frame 0 CallerTransport.frame [.trap]]⟩
  | .done => ⟨after, CallerTransport.frame, [.trap]⟩

def rank : Phase → Nat
  | .start => 6 | .invoke => 5 | .call => 4 | .host => 3
  | .label => 2 | .frame => 1 | .done => 0

def Admitted (A : Prop) : Phase → Prop
  | .label | .frame | .done => A
  | _ => True
end Silmaril.Wasm.V1.SOS.MutationClassification

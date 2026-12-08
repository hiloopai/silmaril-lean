module
public import Silmaril.Wasm.V1.SOS.Instantiated.Thms
public import Silmaril.Wasm.V1.SOS.FamilyInversion.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Success
open Silmaril.Wasm.Execution.Core

def source (n : Nat) : Silmaril.Wasm.Module := (NopFamily.sourceModule n).toLime.toCore

def mapped (H : Type) (n : Nat) : Config H :=
  (NoStart.initial (NopFamily.prepared ({} : V1.Execution.Store H) n)).toLime.toCore

inductive Phase where
  | start | invoke | body (remaining : Nat) | frameDone | done
  deriving DecidableEq, Repr

def config (H : Type) (n : Nat) : Phase → Config H
  | .start => ⟨(mapped H n).store, (mapped H n).frame, [.plain (.call ⟨0⟩)]⟩
  | .invoke => mapped H n
  | .body k => ⟨(mapped H n).store, (mapped H n).frame,
      [.frame 0 (mapped H n).frame [.label 0 [] (List.replicate k (.plain .nop))]]⟩
  | .frameDone => ⟨(mapped H n).store, (mapped H n).frame, [.frame 0 (mapped H n).frame []]⟩
  | .done => ⟨(mapped H n).store, (mapped H n).frame, []⟩

abbrev entry (H : Type) (n : Nat) := config H n .start

def rank (n : Nat) : Phase → Nat
  | .start => n+4
  | .invoke => n+3
  | .body k => k+2
  | .frameDone => 1
  | .done => 0

/-- Void success at three distinct existing representation boundaries. -/
def nativeResult : Silmaril.Wasm.Execution.Runtime.Result := .values []
def coreResult : Result := .values []
def observation : Behaviour Val := .returns []
end Silmaril.Wasm.V1.SOS.Success

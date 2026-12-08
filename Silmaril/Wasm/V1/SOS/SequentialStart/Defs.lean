module
public import Silmaril.Wasm.V1.SOS.CallerPolicy.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialStart
open Silmaril.Wasm.Execution.Core
abbrev NativeResult := HostTransport.NativeResult

def function : V1.Func := ⟨⟨0⟩, [], [.call ⟨0⟩, .call ⟨0⟩]⟩
def sourceModule : V1.Module := {CallerStart.sourceModule with funcs := [function]}
def prepared : V1.Execution.Prepared Unit :=
  {CallerStart.prepared HostTransport.nativeStore ⟨0⟩ with
    store := {HostTransport.nativeStore with funcs := HostTransport.nativeStore.funcs ++
      [.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) function]}}
def store : Store Unit := (prepared.store.mapCode V1.Func.toLime).toCore
def source := sourceModule.toLime.toCore
abbrev frame := CallerTransport.frame
def wrap (s : Store Unit) (code : List Admin) : Config Unit :=
  ⟨s, frame, [.frame 0 frame [.label 0 [] code]]⟩
def call : Admin := .plain (.call ⟨0⟩)
def invoke : List Admin := [.ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]

/-- First raw nonempty replies are EXCLUDED, not presumed to block before call2. -/
structure Adequate (host : HostSemantics Unit) (F T : Store Unit → Prop)
    (G : Store Unit → NativeResult → Store Unit → Prop) (D₀ : Prop) (D₁ : Store Unit → Prop) : Prop where
  first : ∀ t r, host () store [] (.returned t r) ↔
    (F t ∧ r = Result.values []) ∨ (T t ∧ r = .trap)
  firstDiv : host () store [] .diverged ↔ D₀
  second : ∀ s, F s → ∀ t r, host () s [] (.returned t r) ↔ ∃ q, G s q t ∧ r = q.toCore
  secondDiv : ∀ s, F s → host () s [] .diverged ↔ D₁ s
  hostLookup : ∀ s, F s → s.funcs[0]? = some HostTransport.hostFunction
end Silmaril.Wasm.V1.SOS.SequentialStart

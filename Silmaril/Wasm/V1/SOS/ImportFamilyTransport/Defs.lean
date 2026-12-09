module
public import Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyTransport
open ImportFamily

def StoreRel {k : Nat} (ns : NativeStore k) (cs : Silmaril.Wasm.Execution.Core.Store (Fin k)) : Prop :=
  Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase cs = (ns.mapCode V1.Func.toLime).toCore
abbrev NativeOutcome {k : Nat} (src : NativeHost k) (hk : Bound k) (schedule : List (Fin k)) :=
  Outcome (nativeReplies src) schedule (prepared hk schedule).store

/-- Reverse returned lifting at EVERY SAME already-chosen actual endpoint.
Forward adapter contracts and precise lookup do not imply this condition. -/
def ReplyLift {k : Nat} (src : NativeHost k) (R : CoreReplies k) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i remaining p cs, History R hk schedule (i :: remaining) p cs →
    ∀ ns, NativeHistory src hk schedule (i :: remaining) p ns → StoreRel ns cs →
    ∀ r ct, R i cs r ct → ∃ nt, src i ns [] (.returned nt r) ∧ StoreRel nt ct

/-- Target extra returned alternative for the forward-vs-reverse control. -/
def extraHost {k : Nat} : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k) :=
  fun i s args out => updatingHost wordReply i s args out ∨ updatingHost emptyReply i s args out
def extraReplies (k : Nat) : CoreReplies k :=
  fun i s r t => updatingReplies wordReply i s r t ∨ updatingReplies emptyReply i s r t
/-- Names of the actual callback post-stores, not an evaluator. -/
def mixedFirst := bump (⟨0, by decide⟩ : Fin 3) (store threeBound mixed)
def mixedSecond := bump (⟨2, by decide⟩ : Fin 3) mixedFirst
def mixedTrap := bump (⟨1, by decide⟩ : Fin 3) mixedSecond
end Silmaril.Wasm.V1.SOS.ImportFamilyTransport

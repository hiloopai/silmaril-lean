module
public import Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Lift
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Models
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Proofs
open ImportFamily
variable {k : Nat}

theorem extra_compatible :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost (wordReply : Fin k → Nat → NativeResult)) extraHost := by
  constructor
  · exact (core_compatible wordReply).1
  · intro i s args out sc ho hs
    obtain ⟨out', hh, hsim⟩ := (core_compatible wordReply).2 i s args out sc ho hs
    exact ⟨out', Or.inl hh, hsim⟩

theorem extra_history_funcs {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values}
    {s : Silmaril.Wasm.Execution.Core.Store (Fin k)} (hh : History (extraReplies k) hk schedule remaining p s) :
    s.funcs = (store hk schedule).funcs := by
  induction hh with
  | initial => rfl
  | @values i remaining p q cs ct prior hr ih =>
    rcases hr with hr | hr <;> rcases hr with ⟨_, rfl⟩ <;> exact ih

theorem extra_lookup (hk : Bound k) (schedule : List (Fin k)) : Lookup (extraReplies k) hk schedule := by
  intro i remaining p s hh
  rw [extra_history_funcs hh]
  exact store_lookup hk schedule i

/-- Both forward contracts and BOTH precise lookups are inhabited, but reverse lifting fails
at the ACTUAL initial native history endpoint/token/store, not a foreign store. -/
theorem no_extra_reply_lift : ¬ ReplyLift (runtimeHost wordReply) (extraReplies 3) threeBound mixed := by
  intro hs
  have hr : extraReplies 3 ⟨0, by decide⟩ (store threeBound mixed) (.values []) (bump ⟨0, by decide⟩ (store threeBound mixed)) :=
    Or.inr ⟨rfl, rfl⟩
  obtain ⟨nt, hh, _⟩ := hs ⟨0, by decide⟩ _ [] (store threeBound mixed) .initial (prepared threeBound mixed).store
    .initial (initial_related threeBound mixed) (.values []) _ hr
  have he := (Silmaril.Wasm.Execution.Host.Outcome.returned.inj hh.2).2
  cases he

theorem forward_lookup_not_lift :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost (wordReply : Fin 3 → Nat → NativeResult)) (runtimeHost wordReply) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost (wordReply : Fin 3 → Nat → NativeResult)) extraHost ∧
    NativeLookup (runtimeHost wordReply) threeBound mixed ∧ Lookup (extraReplies 3) threeBound mixed ∧
    ¬ ReplyLift (runtimeHost wordReply) (extraReplies 3) threeBound mixed :=
  ⟨runtime_compatible wordReply, extra_compatible, runtime_lookup wordReply threeBound mixed,
    extra_lookup threeBound mixed, no_extra_reply_lift⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Proofs

module
public import Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Proofs
open ImportFamily
variable {k : Nat} {src : NativeHost k} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}

theorem initial_related (hk : Bound k) (schedule : List (Fin k)) : StoreRel (prepared hk schedule).store (store hk schedule) :=
  Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase_toCore _

/-- Extend an arbitrary ALREADY chosen native endpoint; never reselect it. -/
theorem segment_lift_from (hs : ReplyLift src R hk schedule)
    {a b : List (Fin k)} {p q : Values} {cs ct : Silmaril.Wasm.Execution.Core.Store (Fin k)} {ns : NativeStore k}
    (hc : History R hk schedule a p cs) (hn : NativeHistory src hk schedule a p ns) (hrel : StoreRel ns cs)
    (hseg : Segment R a p cs b q ct) :
    ∃ nt, Segment (nativeReplies src) a p ns b q nt ∧ StoreRel nt ct := by
  induction hseg with
  | initial => exact ⟨ns, .initial, hrel⟩
  | @values i remaining p q cs ct prior hr ih =>
    obtain ⟨mn, hm, hmrel⟩ := ih
    obtain ⟨nt, hh, ht⟩ := hs i remaining p cs (segment_trans hc prior) mn (segment_trans hn hm) hmrel (.values q) ct hr
    exact ⟨nt, .values hm hh, ht⟩

theorem history_lift (hs : ReplyLift src R hk schedule) {remaining : List (Fin k)} {p : Values}
    {cs : Silmaril.Wasm.Execution.Core.Store (Fin k)} (h : History R hk schedule remaining p cs) :
    ∃ ns, NativeHistory src hk schedule remaining p ns ∧ StoreRel ns cs :=
  segment_lift_from hs .initial .initial (initial_related hk schedule) h

theorem outcome_lift (hs : ReplyLift src R hk schedule) {ct : Silmaril.Wasm.Execution.Core.Store (Fin k)} {r : NativeResult}
    (hr : Outcome R schedule (store hk schedule) ct r) : ∃ nt, NativeOutcome src hk schedule nt r ∧ StoreRel nt ct := by
  cases hr with
  | values history =>
    obtain ⟨nt, hn, ht⟩ := history_lift hs history
    exact ⟨nt, .values hn, ht⟩
  | @trap i remaining p cs ct history reply =>
    obtain ⟨ns, hn, hrel⟩ := history_lift hs history
    obtain ⟨nt, hh, ht⟩ := hs i remaining p cs history ns hn hrel .trap ct reply
    exact ⟨nt, .trap hn hh, ht⟩

theorem native_of_core_outcome (hs : ReplyLift src R hk schedule) (hl : NativeLookup src hk schedule)
    {ct : Silmaril.Wasm.Execution.Core.Store (Fin k)} {r : NativeResult}
    (hr : Outcome R schedule (store hk schedule) ct r) (hv : CallerStart.VoidResult r) :
    ∃ nt, V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r ∧ StoreRel nt ct := by
  obtain ⟨nt, hn, ht⟩ := outcome_lift hs hr
  exact ⟨nt, native_instantiation_of_outcome hl hn hv, ht⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Proofs

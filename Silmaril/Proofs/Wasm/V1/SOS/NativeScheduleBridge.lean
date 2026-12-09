module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NativeSchedule
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
open Silmaril.Wasm.Execution.Runtime
variable {src : NativeHost} {R : CallSchedule.Replies} {schedule : List Bool}

theorem initial_related (schedule : List Bool) : StoreRel (CallSchedule.prepared schedule).store (CallSchedule.store schedule) := rfl

theorem history_lift (hs : ReplyLift src R schedule) {remaining : List Bool} {p : Values}
    {cs : Silmaril.Wasm.Execution.Core.Store Bool} (h : CallSchedule.History R schedule remaining p cs) :
    ∃ ns, History src schedule remaining p ns ∧ StoreRel ns cs := by
  induction h with
  | initial => exact ⟨_, .initial, initial_related schedule⟩
  | @values b remaining p q s t prior hr ih =>
    obtain ⟨ns, hn, hrel⟩ := ih
    obtain ⟨nt, hh, ht⟩ := hs b remaining p s prior ns hn hrel (.values q) t hr
    exact ⟨nt, .values hn hh, ht⟩

theorem outcome_lift (hs : ReplyLift src R schedule) {ct : Silmaril.Wasm.Execution.Core.Store Bool} {r : NativeResult}
    (hr : CallSchedule.Outcome R schedule ct r) : ∃ nt, Outcome src schedule nt r ∧ StoreRel nt ct := by
  cases hr with
  | values history =>
    obtain ⟨nt, hn, ht⟩ := history_lift hs history
    exact ⟨nt, .values hn, ht⟩
  | @trap b remaining p s t history reply =>
    obtain ⟨ns, hn, hrel⟩ := history_lift hs history
    obtain ⟨nt, hh, ht⟩ := hs b remaining p s history ns hn hrel .trap ct reply
    exact ⟨nt, .trap hn hh, ht⟩

theorem native_of_core_outcome (hs : ReplyLift src R schedule) (hl : Lookup src schedule)
    {ct : Silmaril.Wasm.Execution.Core.Store Bool} {r : NativeResult}
    (hr : CallSchedule.Outcome R schedule ct r) (hv : CallerStart.VoidResult r) :
    ∃ nt, V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r ∧ StoreRel nt ct := by
  obtain ⟨nt, hn, ht⟩ := outcome_lift hs hr
  exact ⟨nt, instantiate_of_outcome hl hn hv, ht⟩

theorem transported_finish {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    {nt : NativeStore} {r : NativeResult}
    (hn : V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r) :
    ∃ d, Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host (CallSchedule.entry schedule) d r.toCore ∧ StoreRel nt d.store := by
  obtain ⟨c, d, hi, hp, ho, hstore, _, _⟩ := (hn.toLime hl).toCore hc (CallSchedule.bounds schedule)
  rw [CallSchedule.instantiate_inv schedule hi] at hp
  exact ⟨d, ⟨hp, ho⟩, hstore⟩

/-- Explicit same-chosen-endpoint lifting is independent of the unilateral adapter contracts. -/
theorem projected_instantiation_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
    (hs : ReplyLift src R schedule) (hln : Lookup src schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (P : Silmaril.Wasm.Execution.Core.Store Bool → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r ∧ P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, CallSchedule.Outcome R schedule ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) := by
  constructor
  · rintro ⟨nt, hn, hP⟩
    obtain ⟨d, hf, hstore⟩ := transported_finish hl hc hn
    obtain ⟨ct, q, hq, hv, he, hr⟩ := (CallSchedule.finishes_iff ha hlc d r.toCore).mp hf
    have heq : q = r := HostTransport.runtime_result_inj hr.symm
    subst q
    subst d
    exact ⟨ct, hq, hv, by simpa only [StoreRel] using hstore ▸ hP⟩
  · rintro ⟨ct, hr, hv, hP⟩
    obtain ⟨nt, hn, hstore⟩ := native_of_core_outcome hs hln hr hv
    exact ⟨nt, hn, by rw [← hstore]; exact hP⟩

theorem module_exact {nt : NativeStore} {r : NativeResult} {m : ModuleInst}
    (h : V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] nt m r) :
    m = (CallSchedule.prepared schedule).module := by
  obtain ⟨p, hp, hm, _⟩ := h.prepared
  rw [CallSchedule.prepare_exact schedule] at hp
  have he := Option.some.inj hp
  subst p
  exact hm.symm

/-- Necessity is portable result existence, not direct native raw-state inversion. -/
theorem finite_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
    (hs : ReplyLift src R schedule) (hln : Lookup src schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r) ↔ ∃ nt, Outcome src schedule nt r ∧ CallerStart.VoidResult r := by
  constructor
  · rintro ⟨nt, hn⟩
    obtain ⟨ct, hr, hv, _⟩ := (projected_instantiation_iff ha hlc hs hln hl hc (fun _ => True) r).mp ⟨nt, hn, trivial⟩
    obtain ⟨nt, hn, _⟩ := outcome_lift hs hr
    exact ⟨nt, hn, hv⟩
  · rintro ⟨nt, hn, hv⟩
    exact ⟨nt, instantiate_of_outcome hln hn hv⟩

theorem projected_finish {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
    (hs : ReplyLift src R schedule) (hln : Lookup src schedule)
    {c d : Silmaril.Wasm.Execution.Core.Config Bool} {res : Silmaril.Wasm.Execution.Core.Result}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source schedule) [.func 0, .func 1] c)
    (hf : Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host c d res) :
    ∃ nt r, V1.Execution.Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r ∧ StoreRel nt d.store ∧ d.frame = CallSchedule.frame ∧ res = r.toCore := by
  obtain ⟨ct, r, hr, hv, rfl, he⟩ := (CallSchedule.instantiated_finishes_iff ha hlc hi d res).mp hf
  obtain ⟨nt, hn, ht⟩ := native_of_core_outcome hs hln hr hv
  exact ⟨nt, r, hn, ht, rfl, he⟩
end Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs

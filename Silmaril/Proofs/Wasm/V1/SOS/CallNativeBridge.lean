module
public import Silmaril.Wasm.V1.SOS.CallNative.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallNative
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallNative.Proofs
open Silmaril.Wasm.Execution.Runtime
variable {src : NativeHost} {R : CallSequence.Replies} {n : Nat}

theorem initial_related (n : Nat) : CallerPolicy.StoreRel (CallSequence.prepared n).store (CallSequence.store n) := by
  rfl

theorem history_lift (hs : ReplyLift src R n) {k : Nat} {p : Values} {cs : Silmaril.Wasm.Execution.Core.Store Unit}
    (h : CallSequence.History R n k p cs) : ∃ ns, History src n k p ns ∧ CallerPolicy.StoreRel ns cs := by
  induction h with
  | initial => exact ⟨_, .initial, initial_related n⟩
  | @values k p q s t prior hr ih =>
    obtain ⟨ns, hn, hrel⟩ := ih
    obtain ⟨nt, hh, ht⟩ := hs k p s prior ns hn hrel (.values q) t hr
    exact ⟨nt, .values hn hh, ht⟩

theorem outcome_lift (hs : ReplyLift src R n) {ct : Silmaril.Wasm.Execution.Core.Store Unit} {r : NativeResult}
    (hr : CallSequence.Outcome R n ct r) : ∃ nt, Outcome src n nt r ∧ CallerPolicy.StoreRel nt ct := by
  cases hr with
  | values history =>
    obtain ⟨nt, hn, ht⟩ := history_lift hs history
    exact ⟨nt, .values hn, ht⟩
  | @trap k p s t history reply =>
    obtain ⟨ns, hn, hrel⟩ := history_lift hs history
    obtain ⟨nt, hh, ht⟩ := hs k p s history ns hn hrel .trap ct reply
    exact ⟨nt, .trap hn hh, ht⟩

theorem native_of_core_outcome (hs : ReplyLift src R n) (hl : Lookup src n)
    {ct : Silmaril.Wasm.Execution.Core.Store Unit} {r : NativeResult}
    (hr : CallSequence.Outcome R n ct r) (hv : CallerStart.VoidResult r) :
    ∃ nt, V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r ∧ CallerPolicy.StoreRel nt ct := by
  obtain ⟨nt, hn, ht⟩ := outcome_lift hs hr
  exact ⟨nt, instantiate_of_outcome hl hn hv, ht⟩

/-- Actual native run through BOTH unchanged adapters, with erased final store. -/
theorem transported_finish {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    {nt : NativeStore} {r : NativeResult}
    (hn : V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r) :
    ∃ d, Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host (CallSequence.entry n) d r.toCore ∧
      CallerPolicy.StoreRel nt d.store := by
  obtain ⟨c, d, hi, hp, ho, hstore, _, _⟩ := (hn.toLime hl).toCore hc (CallSequence.bounds n)
  rw [CallSequence.instantiate_inv n hi] at hp
  exact ⟨d, ⟨hp, ho⟩, hstore⟩

/-- Exact projected finite classification. Forward contracts do NOT supply hs. -/
theorem projected_instantiation_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hs : ReplyLift src R n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (P : Silmaril.Wasm.Execution.Core.Store Unit → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r ∧ P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, CallSequence.Outcome R n ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) := by
  constructor
  · rintro ⟨nt, hn, hP⟩
    obtain ⟨d, hf, hstore⟩ := transported_finish hl hc hn
    obtain ⟨ct, q, hq, hv, he, hr⟩ := (CallSequence.finishes_iff ha hlc d r.toCore).mp hf
    have heq : q = r := HostTransport.runtime_result_inj hr.symm
    subst q
    subst d
    exact ⟨ct, hq, hv, by simpa only [CallerPolicy.StoreRel] using hstore ▸ hP⟩
  · rintro ⟨ct, hr, hv, hP⟩
    obtain ⟨nt, hn, hstore⟩ := native_of_core_outcome hs hln hr hv
    exact ⟨nt, hn, by rw [← hstore]; exact hP⟩
theorem module_exact {nt : NativeStore} {r : NativeResult} {m : ModuleInst}
    (h : V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] nt m r) :
    m = (CallSequence.prepared n).module := by
  obtain ⟨p, hp, hm, _⟩ := h.prepared
  rw [CallSequence.prepare_exact n] at hp
  have he := Option.some.inj hp
  subst p
  exact hm.symm

/-- Finite result existence is exactly supported native logical outcome existence;
necessity here uses both adapters and explicit reverse lifting, not native inversion. -/
theorem finite_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hs : ReplyLift src R n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r) ↔ ∃ nt, Outcome src n nt r ∧ CallerStart.VoidResult r := by
  constructor
  · rintro ⟨nt, hn⟩
    obtain ⟨ct, hr, hv, _⟩ := (projected_instantiation_iff ha hlc hs hln hl hc (fun _ => True) r).mp ⟨nt, hn, trivial⟩
    obtain ⟨nt, hn, _⟩ := outcome_lift hs hr
    exact ⟨nt, hn, hv⟩
  · rintro ⟨nt, hn, hv⟩
    exact ⟨nt, instantiate_of_outcome hln hn hv⟩

theorem projected_finish {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n) (hs : ReplyLift src R n) (hln : Lookup src n)
    {c d : Silmaril.Wasm.Execution.Core.Config Unit} {res : Silmaril.Wasm.Execution.Core.Result}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host HostTransport.coreStore (CallSequence.source n) [.func 0] c)
    (hf : Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host c d res) :
    ∃ nt r, V1.Execution.Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r ∧ CallerPolicy.StoreRel nt d.store ∧ d.frame = CallSequence.frame ∧ res = r.toCore := by
  obtain ⟨ct, r, hr, hv, rfl, he⟩ := (CallSequence.instantiated_finishes_iff ha hlc hi d res).mp hf
  obtain ⟨nt, hn, ht⟩ := native_of_core_outcome hs hln hr hv
  exact ⟨nt, r, hn, ht, rfl, he⟩
end Silmaril.Wasm.V1.SOS.CallNative.Proofs

module
public import Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Lift
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Proofs
open Silmaril.Wasm.Execution.Runtime
open ImportFamily ImportFamilyFinite
variable {k : Nat} {src : NativeHost k} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}

theorem transported_finish {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) {nt : NativeStore k} {r : NativeResult}
    (hn : V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r) :
    ∃ d, Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host (entry hk schedule) d r.toCore ∧ StoreRel nt d.store := by
  obtain ⟨c, d, hi, hp, ho, hstore, _, _⟩ := (hn.toLime hl).toCore hc (bounds hk schedule)
  rw [supplied_toCore] at hi
  rw [instantiate_inv hk schedule hi] at hp
  exact ⟨d, ⟨hp, ho⟩, hstore⟩

/-- Arbitrary erased-store predicates; never raw cross-language equality. -/
theorem projected_instantiation_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
    (hs : ReplyLift src R hk schedule) (hln : NativeLookup src hk schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (P : Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r ∧
      P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, Outcome R schedule (store hk schedule) ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) := by
  constructor
  · rintro ⟨nt, hn, hP⟩
    obtain ⟨d, hf, hstore⟩ := transported_finish hl hc hn
    obtain ⟨ct, q, hq, hv, he, hr⟩ := (finishes_iff ha hlc d r.toCore).mp hf
    have heq : q = r := HostTransport.runtime_result_inj hr.symm
    subst q
    subst d
    exact ⟨ct, hq, hv, by simpa only [StoreRel] using hstore ▸ hP⟩
  · rintro ⟨ct, hr, hv, hP⟩
    obtain ⟨nt, hn, hstore⟩ := native_of_core_outcome hs hln hr hv
    exact ⟨nt, hn, by rw [← hstore]; exact hP⟩

/-- Only successful NONFINAL replies require a new lookup, at the actual next head/store. -/
theorem projected_instantiation_iff_of_after {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : LookupAfter R hk schedule)
    (hs : ReplyLift src R hk schedule) (hln : NativeLookupAfter src hk schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (P : Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r ∧
      P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, Outcome R schedule (store hk schedule) ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) :=
  projected_instantiation_iff ha (lookup_of_after hlc) hs (native_lookup_of_after hln) hl hc P r

/-- Portable result existence: does NOT classify the original arbitrary native raw trace/store. -/
theorem finite_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
    (hs : ReplyLift src R hk schedule) (hln : NativeLookup src hk schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r) ↔
      ∃ nt, NativeOutcome src hk schedule nt r ∧ CallerStart.VoidResult r := by
  constructor
  · rintro ⟨nt, hn⟩
    obtain ⟨ct, hr, hv, _⟩ := (projected_instantiation_iff ha hlc hs hln hl hc (fun _ => True) r).mp ⟨nt, hn, trivial⟩
    obtain ⟨nt, hn, _⟩ := outcome_lift hs hr
    exact ⟨nt, hn, hv⟩
  · rintro ⟨nt, hn, hv⟩
    exact ⟨nt, native_instantiation_of_outcome hln hn hv⟩

theorem projected_finish {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
    (hs : ReplyLift src R hk schedule) (hln : NativeLookup src hk schedule)
    {c d : Silmaril.Wasm.Execution.Core.Config (Fin k)} {res : Silmaril.Wasm.Execution.Core.Result}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c)
    (hf : Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host c d res) :
    ∃ nt r, V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r ∧
      StoreRel nt d.store ∧ d.frame = frame k ∧ res = r.toCore := by
  obtain ⟨ct, r, hr, hv, rfl, he⟩ := (admitted_finishes_iff ha hlc hi d res).mp hf
  obtain ⟨nt, hn, ht⟩ := native_of_core_outcome hs hln hr hv
  exact ⟨nt, r, hn, ht, rfl, he⟩

theorem module_exact {nt : NativeStore k} {r : NativeResult} {m : ModuleInst}
    (h : V1.Execution.Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt m r) : m = moduleInstance k := by
  obtain ⟨p, hp, hm, _⟩ := h.prepared
  rw [prepare_exact hk schedule] at hp
  have he := Option.some.inj hp
  subst p
  exact hm.symm
end Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Proofs

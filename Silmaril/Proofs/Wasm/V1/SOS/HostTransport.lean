module
public import Silmaril.Wasm.V1.SOS.HostTransport.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostTransport.Proofs
open Silmaril.Wasm.Execution.Core

 theorem lime_compatible (R : NativeResult → Prop) (D : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime
      (runtimeHost R D) (runtimeHost R D) := by
  intro h s args out ho
  cases out with
  | returned after r => rcases ho with ⟨ha, rfl, hr⟩; exact ⟨ha, rfl, hr⟩
  | diverged => exact ho

 theorem core_compatible (R : NativeResult → Prop) (D : Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost R D) (coreHost R D) := by
  constructor
  · intro h s args after r ho hwf
    rcases ho with ⟨_, rfl, _⟩
    exact ⟨hwf, Silmaril.ListExt.refl _ _⟩
  · intro h s args out sc ho hs
    cases out with
    | returned after r =>
      rcases ho with ⟨ha, rfl, hr⟩
      subst args
      exact ⟨.returned sc r.toCore, ⟨rfl, rfl, r, hr, rfl⟩, hs, rfl⟩
    | diverged =>
      rcases ho with ⟨ha, hd⟩
      subst args
      exact ⟨.diverged, ⟨rfl, hd⟩, trivial⟩

 theorem bounds : Silmaril.Wasm.Lime1.Execution.InstantiationBounds limeStore HostStart.sourceModule.toLime := by
  have hwf : Silmaril.Wasm.Lime1.Execution.StoreWF limeStore := by
    constructor
    · intro i t m c h
      cases i <;> simp [limeStore, nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode,
        Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode] at h
    · simp [limeStore, nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode]
  constructor
  · exact hwf
  all_goals simp [limeStore, nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode,
    HostStart.sourceModule, V1.Module.toLime]

 theorem allocation : allocModule? coreStore source [.func 0] [] [] [] = some (coreStore, frame.module) := rfl

 theorem instantiate_inv {host : HostSemantics Unit} {c : Config Unit}
    (h : Instantiate .spec host coreStore source [.func 0] c) : c = entry := by
  obtain ⟨s₁, s₂, s₃, s₄, f₁, f₂, f₃, valsG, refsT, refsE, mi, hg, ht, he, ha, hc⟩ := h.run
  change EvalGlobals _ _ _ _ [] [] _ _ _ at hg
  cases hg
  change EvalExprs _ _ _ _ [] _ _ _ at ht
  cases ht
  change EvalExprss _ _ _ _ [] _ _ _ at he
  cases he
  rw [allocation] at ha
  cases ha
  exact hc

 theorem exists_entry (host : HostSemantics Unit) : Instantiate .spec host coreStore source [.func 0] entry := by
  have hi := (HostStart.imports_iff nativeStore ⟨0⟩).mpr ⟨.host ⟨[], []⟩ (), rfl, rfl⟩
  have hp := V1.Execution.prepare?_toLime nativeStore HostStart.sourceModule [.func ⟨0⟩]
    (HostStart.prepare_exact nativeStore ⟨0⟩)
  obtain ⟨c, s, hc, _⟩ := Silmaril.Wasm.Lime1.Execution.prepare_core
    (tgt := host) bounds HostStart.valid.toLime hi.toLime hp
  exact instantiate_inv hc ▸ hc

 theorem start_step (host : HostSemantics Unit) : Step .spec host entry parked :=
  .call (a := 0) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.host ⟨[], []⟩ () : Silmaril.Wasm.Execution.Runtime.FuncInst Silmaril.Wasm.Lime1.Func Unit)) rfl rfl

 theorem start_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host entry d) : d = parked :=
  h.call_inv_of (a := 0) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.host ⟨[], []⟩ () : Silmaril.Wasm.Execution.Runtime.FuncInst Silmaril.Wasm.Lime1.Func Unit)) rfl rfl

 theorem parked_step_iff (R : NativeResult → Prop) (D : Prop) (d : Config Unit) :
    Step .spec (coreHost R D) parked d ↔
      (∃ r, R r ∧ d = finished r.toCore) ∨ (D ∧ d = parked) := by
  constructor
  · intro h
    obtain ⟨vs₁, vs₂, ps, rs, hv, _, _, ho⟩ := h.callRef_host_inv (vs := [])
      (a := 0) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
        (.host ⟨[], []⟩ () : Silmaril.Wasm.Execution.Runtime.FuncInst Silmaril.Wasm.Lime1.Func Unit)) (hh := ())
      (by trivial) rfl rfl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv.symm
    rcases ho with ⟨s, res, ⟨_, hstore, r, hr, he⟩, hd⟩ | ⟨⟨_, hd⟩, he⟩
    · subst s res
      exact .inl ⟨r, hr, hd⟩
    · exact .inr ⟨hd, he⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨hd, rfl⟩)
    · exact .callRefHost (vs := []) (ps := .nil) (rs := .nil) (by trivial) rfl
        (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl ⟨rfl, rfl, r, hr, rfl⟩
    · exact .callRefHostDiv (vs := []) (ps := .nil) (rs := .nil) (by trivial) rfl
        (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl ⟨rfl, hd⟩

 theorem callout_step_iff (R : NativeResult → Prop) (D : Prop) (s : Store Unit) (f : Frame)
    (hf : s.funcs[0]? = some hostFunction) (d : Config Unit) :
    Step .spec (coreHost R D) (callout s f) d ↔
      (∃ r, R r ∧ d = resultAt s f r.toCore) ∨ (D ∧ d = callout s f) := by
  constructor
  · intro h
    obtain ⟨vs₁, vs₂, ps, rs, hv, _, _, ho⟩ := h.callRef_host_inv (vs := [])
      (a := 0) (fi := hostFunction) (hh := ()) (by trivial) hf rfl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv.symm
    rcases ho with ⟨s', res, ⟨_, hstore, r, hr, he⟩, hd⟩ | ⟨⟨_, hd⟩, he⟩
    · subst s' res
      exact .inl ⟨r, hr, hd⟩
    · exact .inr ⟨hd, he⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨hd, rfl⟩)
    · exact .callRefHost (vs := []) (ps := .nil) (rs := .nil) (by trivial) hf
        (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl ⟨rfl, rfl, r, hr, rfl⟩
    · exact .callRefHostDiv (vs := []) (ps := .nil) (rs := .nil) (by trivial) hf
        (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl ⟨rfl, hd⟩

 theorem result_admin_inj {a b : Result} (h : a.toAdmin = b.toAdmin) : a = b := by
  have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv h
  cases a <;> cases b <;>
    simp [Result.toAdmin, Silmaril.Wasm.SingleThreaded.Det.fnv_vals,
      Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf
  all_goals simp_all

 theorem parked_not_result (r : Result) : parked.code ≠ r.toAdmin := by
  intro h
  have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv h
  cases r <;> simp [parked, Result.toAdmin, Silmaril.Wasm.SingleThreaded.Det.fnv_vals,
    Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

 theorem entry_not_result (r : Result) : entry.code ≠ r.toAdmin := by
  intro h
  have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv h
  cases r <;> simp [entry, Result.toAdmin, Silmaril.Wasm.SingleThreaded.Det.fnv_vals,
    Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

 theorem parked_reachable (R : NativeResult → Prop) (D : Prop) {d : Config Unit}
    (h : Steps .spec (coreHost R D) parked d) :
    d = parked ∨ ∃ r, R r ∧ d = finished r.toCore := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hs ih =>
    rcases ih with rfl | ⟨r, hr, rfl⟩
    · rcases (parked_step_iff R D _).mp hs with ⟨r, hr, hd⟩ | ⟨_, hd⟩
      · exact .inr ⟨r, hr, hd⟩
      · exact .inl hd
    · exact False.elim (Step.result_stuck r.toCore hs)

 theorem finishes_iff (R : NativeResult → Prop) (D : Prop) (d : Config Unit) (r : Result) :
    Entry.Finishes .spec (coreHost R D) entry d r ↔
      Entry.Finishes .spec (coreHost R D) parked d r := by
  constructor
  · rintro ⟨hs, hc⟩
    rcases hs.cases_head with rfl | ⟨e, he, hd⟩
    · exact False.elim (entry_not_result r hc)
    · rw [start_successor he] at hd
      exact ⟨hd, hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨(Relation.ReflTransGen.single (start_step _)).trans hs, hc⟩

 theorem result_iff (R : NativeResult → Prop) (D : Prop) (res : Result) :
    (∃ d, Entry.Finishes .spec (coreHost R D) entry d res) ↔ ∃ r, R r ∧ res = r.toCore := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨hs, hc⟩ := (finishes_iff R D d res).mp hd
    rcases parked_reachable R D hs with rfl | ⟨r, hr, rfl⟩
    · exact False.elim (parked_not_result res hc)
    · exact ⟨r, hr, (result_admin_inj hc).symm⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨finished r.toCore, (finishes_iff R D _ _).mpr ⟨?_, rfl⟩⟩
    exact Relation.ReflTransGen.single ((parked_step_iff R D _).mpr (.inl ⟨r, hr, rfl⟩))

 theorem parked_divergence_iff (R : NativeResult → Prop) (D : Prop) :
    Diverges .spec (coreHost R D) parked ↔ D := by
  constructor
  · intro h
    obtain ⟨d, hs, hd⟩ := h.unfold
    rcases (parked_step_iff R D _).mp hs with ⟨r, _, rfl⟩ | ⟨hd, _⟩
    · obtain ⟨e, he, _⟩ := hd.unfold
      exact False.elim (Step.result_stuck r.toCore he)
    · exact hd
  · intro hd
    exact ⟨fun _ => parked, rfl, fun _ => (parked_step_iff R D _).mpr (.inr ⟨hd, rfl⟩)⟩

 theorem divergence_iff (R : NativeResult → Prop) (D : Prop) :
    Diverges .spec (coreHost R D) entry ↔ D := by
  constructor
  · intro h
    obtain ⟨d, hs, hd⟩ := h.unfold
    rw [start_successor hs] at hd
    exact (parked_divergence_iff R D).mp hd
  · intro hd
    exact InfiniteTrace.fold (start_step _) ((parked_divergence_iff R D).mpr hd)

 theorem behaviour_iff (R : NativeResult → Prop) (D : Prop) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (coreHost R D) entry ↔
      (∃ r, R r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D) := by
  constructor
  · rintro (⟨d, res, hs, hc, hb⟩ | ⟨hb, hd⟩)
    · obtain ⟨r, hr, rfl⟩ := (result_iff R D res).mp ⟨d, hs, hc⟩
      exact .inl ⟨r, hr, hb⟩
    · exact .inr ⟨hb, (divergence_iff R D).mp hd⟩
  · rintro (⟨r, hr, hb⟩ | ⟨hb, hd⟩)
    · obtain ⟨d, hs, hc⟩ := (result_iff R D r.toCore).mpr ⟨r, hr, rfl⟩
      exact .inl ⟨d, r.toCore, hs, hc, hb⟩
    · exact .inr ⟨hb, (divergence_iff R D).mpr hd⟩

 theorem instantiated_behaviours (R : NativeResult → Prop) (D : Prop) {c : Config Unit}
    (h : Instantiate .spec (coreHost R D) coreStore source [.func 0] c) :
    behavioursOf .spec (coreHost R D) c =
      {b | (∃ r, R r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D)} := by
  rw [instantiate_inv h]
  ext b
  exact behaviour_iff R D b

 theorem transported_return (R : NativeResult → Prop) (D : Prop) (r : NativeResult) (hr : R r) :
    ∃ c d, Instantiate .spec (coreHost R D) coreStore source [.func 0] c ∧
      Entry.Finishes .spec (coreHost R D) c d r.toCore ∧
      Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = coreStore := by
  have hi := (HostStart.instantiation_iff (runtimeHost R D) nativeStore nativeStore ⟨0⟩ () rfl
    (HostStart.instanceFor ⟨0⟩) r).mpr ⟨rfl, rfl, rfl, hr⟩
  obtain ⟨c, d, hc, hs, ho, hstore, _⟩ := (hi.toLime (lime_compatible R D)).toCore (core_compatible R D) bounds
  exact ⟨c, d, hc, ⟨hs, ho⟩, hstore⟩

 theorem transported_divergence (R : NativeResult → Prop) (D : Prop) (hd : D) :
    ∃ c, Instantiate .spec (coreHost R D) coreStore source [.func 0] c ∧
      Diverges .spec (coreHost R D) c := by
  have hi := (HostStart.instantiation_diverges_iff (runtimeHost R D) nativeStore ⟨0⟩ () rfl).mpr ⟨rfl, hd⟩
  exact (V1.Execution.instantiationDiverges_toLime (lime_compatible R D) hi).toCore (core_compatible R D) bounds

 theorem runtime_result_inj : Function.Injective Silmaril.Wasm.Execution.Runtime.Result.toCore := by
  have hv : Function.Injective Silmaril.Wasm.Execution.Runtime.Value.toCore := by
    intro a b h
    cases a
    cases b
    cases h
    rfl
  intro a b h
  cases a with
  | trap => cases b <;> simp_all [Silmaril.Wasm.Execution.Runtime.Result.toCore]
  | values vs =>
    cases b with
    | trap => cases h
    | values ws =>
      have hm := Result.values.inj h
      exact congrArg Silmaril.Wasm.Execution.Runtime.Result.values ((List.map_injective_iff.mpr hv) hm)

 theorem native_result_iff (R : NativeResult → Prop) (D : Prop) (r : NativeResult) :
    (∃ d, Entry.Finishes .spec (coreHost R D) entry d r.toCore) ↔
      V1.Execution.Instantiation (runtimeHost R D) nativeStore HostStart.sourceModule [.func ⟨0⟩]
        nativeStore (HostStart.instanceFor ⟨0⟩) r := by
  rw [result_iff, HostStart.instantiation_iff (runtimeHost R D) nativeStore nativeStore ⟨0⟩ () rfl]
  simp only [runtimeHost, true_and]
  constructor
  · rintro ⟨q, hq, he⟩
    exact runtime_result_inj he ▸ hq
  · intro hr
    exact ⟨r, hr, rfl⟩

 theorem native_divergence_iff (R : NativeResult → Prop) (D : Prop) :
    Diverges .spec (coreHost R D) entry ↔
      V1.Execution.InstantiationDiverges (runtimeHost R D) nativeStore HostStart.sourceModule [.func ⟨0⟩] := by
  rw [divergence_iff, HostStart.instantiation_diverges_iff (runtimeHost R D) nativeStore ⟨0⟩ () rfl]
  simp [runtimeHost]

 theorem blocked_iff (R : NativeResult → Prop) (D : Prop) :
    (∀ d, ¬ Step .spec (coreHost R D) parked d) ↔ (∀ r, ¬ R r) ∧ ¬ D := by
  simp only [parked_step_iff]
  constructor
  · intro h
    exact ⟨fun r hr => h _ (.inl ⟨r, hr, rfl⟩), fun hd => h _ (.inr ⟨hd, rfl⟩)⟩
  · rintro ⟨hr, hd⟩ d (⟨r, h, _⟩ | ⟨h, _⟩)
    · exact hr r h
    · exact hd h
end Silmaril.Wasm.V1.SOS.HostTransport.Proofs

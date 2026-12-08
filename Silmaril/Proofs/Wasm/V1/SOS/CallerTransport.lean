module
public import Silmaril.Wasm.V1.SOS.CallerTransport.Defs
public import Silmaril.Proofs.Wasm.V1.SOS.CallerTransportExit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerTransport.Proofs
open Silmaril.Wasm.Execution.Core
open HostTransport (NativeResult runtimeHost coreHost)

 theorem bounds : Silmaril.Wasm.Lime1.Execution.InstantiationBounds HostTransport.limeStore CallerStart.sourceModule.toLime := by
  constructor
  · exact HostTransport.bounds.storeWF
  all_goals simp [CallerStart.sourceModule, HostStart.sourceModule, V1.Module.toLime,
    HostTransport.limeStore, HostTransport.nativeStore, Silmaril.Wasm.Execution.Runtime.Store.mapCode]

 theorem allocation : allocModule? HostTransport.coreStore source [.func 0] [] [] [] = some (store, frame.module) := rfl

 theorem instantiate_inv {host : HostSemantics Unit} {c : Config Unit}
    (h : Instantiate .spec host HostTransport.coreStore source [.func 0] c) : c = entry := by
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

 theorem exists_entry (host : HostSemantics Unit) : Instantiate .spec host HostTransport.coreStore source [.func 0] entry := by
  have hi := (CallerStart.imports_iff HostTransport.nativeStore ⟨0⟩).mpr ⟨.host ⟨[], []⟩ (), rfl, rfl⟩
  have hp := V1.Execution.prepare?_toLime HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
    (CallerStart.prepare_exact HostTransport.nativeStore ⟨0⟩)
  obtain ⟨c, s, hc, _⟩ := Silmaril.Wasm.Lime1.Execution.prepare_core
    (tgt := host) bounds CallerStart.valid.toLime hi.toLime hp
  exact instantiate_inv hc ▸ hc

 theorem start_step (host : HostSemantics Unit) : Step .spec host entry (config .invoke) :=
  .call (a := 1) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) CallerStart.function.toLime)) rfl rfl

 theorem start_successor {host : HostSemantics Unit} {d : Config Unit} (h : Step .spec host entry d) : d = config .invoke :=
  h.call_inv_of (a := 1) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) CallerStart.function.toLime)) rfl rfl

 theorem invoke_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host (config .invoke) d) : d = config .call := by
  have he := h.callRef_wasm_inv_exact (vs := []) (a := 1)
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) CallerStart.function.toLime))
    (code := CallerStart.function.toLime.toCore) (by trivial) rfl rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl
  exact he

 theorem running_inv {host : HostSemantics Unit} (b : Bool) {d : Config Unit}
    (h : Step .spec host (wrap (runningCode b)) d) :
    ∃ s' f' code, Step .spec host ⟨store, frame, runningCode b⟩ ⟨s', f', code⟩ ∧
      d = ⟨s', frame, [.frame 0 f' [.label 0 [] code]]⟩ := by
  obtain ⟨s', f', code, hs, hd⟩ := Termination.frame_label_inv h
  rcases hs.label_inv with ⟨s'', f'', code', hi, he⟩ | ⟨out, hx, _⟩
  · cases he
    exact ⟨_, _, _, hi, hd⟩
  · exact False.elim (no_label_call_exit b hx)

 theorem call_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host (config .call) d) : d = config .host := by
  obtain ⟨s', f', code, hs, hd⟩ := running_inv false h
  have he := hs.call_inv_of (a := 0) (fi := HostTransport.hostFunction) rfl rfl
  cases he
  exact hd

 theorem host_step_iff (R : NativeResult → Prop) (D : Prop) (d : Config Unit) :
    Step .spec (coreHost R D) (config .host) d ↔
      (∃ r, R r ∧ d = config (.label r)) ∨ (D ∧ d = config .host) := by
  constructor
  · intro h
    obtain ⟨s', f', code, hs, hd⟩ := running_inv true h
    rcases (HostTransport.callout_step_iff R D store frame rfl _).mp hs with ⟨r, hr, he⟩ | ⟨hD, he⟩
    · cases he
      exact .inl ⟨r, hr, hd⟩
    · cases he
      exact .inr ⟨hD, hd⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨hd, rfl⟩)
    · exact .ctxtFrame (.ctxtLabel ((HostTransport.callout_step_iff R D store frame rfl _).mpr (.inl ⟨r, hr, rfl⟩)))
    · exact .ctxtFrame (.ctxtLabel ((HostTransport.callout_step_iff R D store frame rfl _).mpr (.inr ⟨hd, rfl⟩)))

 theorem label_successor {host : HostSemantics Unit} {r : NativeResult} {d : Config Unit}
    (h : Step .spec host (config (.label r)) d) : d = config (.frame r) := by
  obtain ⟨s', f', code, hs, hd⟩ := Termination.frame_label_inv h
  rcases hs.label_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, he⟩
  · exact False.elim (Step.result_stuck r.toCore hi)
  · rw [label_result_exit hx] at he
    cases he
    exact hd

 theorem label_step (host : HostSemantics Unit) (r : NativeResult) :
    Step .spec host (config (.label r)) (config (.frame r)) := by
  cases r with
  | trap => exact .ctxtFrame .trapLabel
  | values vs => exact .ctxtFrame (.labelVals (vs := vs.map Silmaril.Wasm.Execution.Runtime.Value.toCore))

 theorem frame_step_iff {host : HostSemantics Unit} (r : NativeResult) (d : Config Unit) :
    Step .spec host (config (.frame r)) d ↔ CallerStart.VoidResult r ∧ d = config (.done r) := by
  constructor
  · intro h
    rcases h.frame_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, hd⟩
    · exact False.elim (Step.result_stuck r.toCore hi)
    · obtain ⟨he, hv⟩ := frame_result_exit hx
      rw [he] at hd
      exact ⟨hv, hd⟩
  · rintro ⟨hv, rfl⟩
    cases r with
    | trap => exact .trapFrame
    | values vs =>
      have hz : vs = [] := hv
      subst vs
      exact .frameVals (vs := []) rfl

 theorem next (R : NativeResult → Prop) (D : Prop) {p : Phase} {d : Config Unit}
    (h : Step .spec (coreHost R D) (config p) d) :
    ∃ q, d = config q ∧ (Admitted R p → Admitted R q) ∧ (rank q < rank p ∨ D) := by
  cases p with
  | start => exact ⟨.invoke, start_successor h, id, .inl (by decide)⟩
  | invoke => exact ⟨.call, invoke_successor h, id, .inl (by decide)⟩
  | call => exact ⟨.host, call_successor h, id, .inl (by decide)⟩
  | host =>
    rcases (host_step_iff R D _).mp h with ⟨r, hr, hd⟩ | ⟨hd, he⟩
    · exact ⟨.label r, hd, fun _ => hr, .inl (by simp [rank])⟩
    · exact ⟨.host, he, id, .inr hd⟩
  | label r => exact ⟨.frame r, label_successor h, id, .inl (by simp [rank])⟩
  | frame r =>
    obtain ⟨hv, he⟩ := (frame_step_iff r _).mp h
    exact ⟨.done r, he, fun hr => ⟨hr, hv⟩, .inl (by simp [rank])⟩
  | done r => exact False.elim (Step.result_stuck r.toCore h)

 theorem reachable (R : NativeResult → Prop) (D : Prop) {c : Config Unit}
    (h : Steps .spec (coreHost R D) entry c) : ∃ p, c = config p ∧ Admitted R p := by
  induction h with
  | refl => exact ⟨.start, rfl, trivial⟩
  | tail _ hs ih =>
    obtain ⟨p, rfl, hp⟩ := ih
    obtain ⟨q, he, hq, _⟩ := next R D hs
    exact ⟨q, he, hq hp⟩

 theorem no_divergence_of_not (R : NativeResult → Prop) (D : Prop) (hn : ¬ D) (p : Phase) :
    ¬ Diverges .spec (coreHost R D) (config p) := by
  have aux : ∀ k p, rank p = k → ¬ Diverges .spec (coreHost R D) (config p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp hd
      obtain ⟨d, hs, hd⟩ := hd.unfold
      obtain ⟨q, hq, _, hr | hD⟩ := next R D hs
      · rw [hq] at hd
        exact ih (rank q) (by omega) q rfl hd
      · exact hn hD
  exact aux (rank p) p rfl

 theorem invoke_step (host : HostSemantics Unit) : Step .spec host (config .invoke) (config .call) :=
  .callRefFunc (vs := []) (ps := .nil) (rs := .nil)
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) CallerStart.function.toLime))
    (code := CallerStart.function.toLime.toCore) (by trivial) rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl

 theorem call_step (host : HostSemantics Unit) : Step .spec host (config .call) (config .host) :=
  .ctxtFrame (.ctxtLabel (.call (a := 0) (fi := HostTransport.hostFunction) rfl rfl))

 theorem prefix_trace (host : HostSemantics Unit) : Steps .spec host entry (config .host) :=
  (Relation.ReflTransGen.single (start_step host)).trans
    ((Relation.ReflTransGen.single (invoke_step host)).trans (Relation.ReflTransGen.single (call_step host)))

 theorem raw_trace (R : NativeResult → Prop) (D : Prop) (r : NativeResult) (hr : R r) :
    Steps .spec (coreHost R D) entry (config (.frame r)) :=
  (prefix_trace _).trans ((Relation.ReflTransGen.single ((host_step_iff R D _).mpr (.inl ⟨r, hr, rfl⟩))).trans
    (Relation.ReflTransGen.single (label_step _ r)))

 theorem trace (R : NativeResult → Prop) (D : Prop) (r : NativeResult) (hr : R r) (hv : CallerStart.VoidResult r) :
    Entry.Finishes .spec (coreHost R D) entry (config (.done r)) r.toCore :=
  ⟨(raw_trace R D r hr).trans (Relation.ReflTransGen.single ((frame_step_iff r _).mpr ⟨hv, rfl⟩)), rfl⟩

 theorem result_phase (R : NativeResult → Prop) {p : Phase} {res : Result}
    (hp : Admitted R p) (hc : (config p).code = res.toAdmin) :
    ∃ r, R r ∧ CallerStart.VoidResult r ∧ res = r.toCore := by
  cases p with
  | done r => exact ⟨r, hp.1, hp.2, (HostTransport.result_admin_inj hc).symm⟩
  | start | invoke | call | host | label r | frame r =>
    have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
    cases res <;> simp [config, wrap, Result.toAdmin, HostTransport.callout,
      Silmaril.Wasm.SingleThreaded.Det.fnv_vals, Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

 theorem result_iff (R : NativeResult → Prop) (D : Prop) (res : Result) :
    (∃ d, Entry.Finishes .spec (coreHost R D) entry d res) ↔
      ∃ r, R r ∧ CallerStart.VoidResult r ∧ res = r.toCore := by
  constructor
  · rintro ⟨d, hs, hc⟩
    obtain ⟨p, rfl, hp⟩ := reachable R D hs
    exact result_phase R hp hc
  · rintro ⟨r, hr, hv, rfl⟩
    exact ⟨_, trace R D r hr hv⟩

 theorem transported_return (R : NativeResult → Prop) (D : Prop) (r : NativeResult) (hr : R r)
    (hv : CallerStart.VoidResult r) :
    ∃ c d, Instantiate .spec (coreHost R D) HostTransport.coreStore source [.func 0] c ∧
      Entry.Finishes .spec (coreHost R D) c d r.toCore ∧
      Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase d.store = store := by
  have hi := (CallerStart.instantiation_iff (runtimeHost R D) HostTransport.nativeStore prepared.store ⟨0⟩ () rfl
    (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r).mpr ⟨rfl, ⟨rfl, rfl, hr⟩, hv⟩
  obtain ⟨c, d, hc, hs, ho, hstore, _⟩ := (hi.toLime (HostTransport.lime_compatible R D)).toCore
    (HostTransport.core_compatible R D) bounds
  exact ⟨c, d, hc, ⟨hs, ho⟩, hstore⟩

 theorem transported_divergence (R : NativeResult → Prop) (D : Prop) (hd : D) :
    ∃ c, Instantiate .spec (coreHost R D) HostTransport.coreStore source [.func 0] c ∧
      Diverges .spec (coreHost R D) c := by
  have hi := (CallerStart.instantiation_diverges_iff (runtimeHost R D) HostTransport.nativeStore ⟨0⟩ () rfl).mpr ⟨rfl, hd⟩
  exact (V1.Execution.instantiationDiverges_toLime (HostTransport.lime_compatible R D) hi).toCore
    (HostTransport.core_compatible R D) bounds

 theorem divergence_iff (R : NativeResult → Prop) (D : Prop) : Diverges .spec (coreHost R D) entry ↔ D := by
  constructor
  · intro h
    by_contra hn
    exact no_divergence_of_not R D hn .start h
  · intro hd
    obtain ⟨c, hc, hh⟩ := transported_divergence R D hd
    exact instantiate_inv hc ▸ hh

 theorem behaviour_iff (R : NativeResult → Prop) (D : Prop) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (coreHost R D) entry ↔
      (∃ r, R r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D) := by
  constructor
  · rintro (⟨d, res, hs, hc, hb⟩ | ⟨hb, hd⟩)
    · obtain ⟨r, hr, hv, rfl⟩ := (result_iff R D res).mp ⟨d, hs, hc⟩
      exact .inl ⟨r, hr, hv, hb⟩
    · exact .inr ⟨hb, (divergence_iff R D).mp hd⟩
  · rintro (⟨r, hr, hv, hb⟩ | ⟨hb, hd⟩)
    · obtain ⟨d, hs, hc⟩ := (result_iff R D r.toCore).mpr ⟨r, hr, hv, rfl⟩
      exact .inl ⟨d, r.toCore, hs, hc, hb⟩
    · exact .inr ⟨hb, (divergence_iff R D).mpr hd⟩

 theorem native_result_iff (R : NativeResult → Prop) (D : Prop) (r : NativeResult) :
    (∃ d, Entry.Finishes .spec (coreHost R D) entry d r.toCore) ↔
      V1.Execution.Instantiation (runtimeHost R D) HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
        prepared.store (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r := by
  rw [result_iff, CallerStart.instantiation_iff (runtimeHost R D) HostTransport.nativeStore prepared.store ⟨0⟩ () rfl]
  simp only [runtimeHost, prepared, true_and]
  constructor
  · rintro ⟨q, hq, hv, he⟩
    have he' := HostTransport.runtime_result_inj he
    exact he' ▸ ⟨hq, hv⟩
  · rintro ⟨hr, hv⟩
    exact ⟨r, hr, hv, rfl⟩

 theorem native_divergence_iff (R : NativeResult → Prop) (D : Prop) :
    Diverges .spec (coreHost R D) entry ↔
      V1.Execution.InstantiationDiverges (runtimeHost R D) HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩] := by
  rw [divergence_iff, CallerStart.instantiation_diverges_iff (runtimeHost R D) HostTransport.nativeStore ⟨0⟩ () rfl]
  simp [runtimeHost]

 theorem instantiated_behaviours (R : NativeResult → Prop) (D : Prop) {c : Config Unit}
    (h : Instantiate .spec (coreHost R D) HostTransport.coreStore source [.func 0] c) :
    behavioursOf .spec (coreHost R D) c =
      {b | (∃ r, R r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D)} := by
  rw [instantiate_inv h]
  ext b
  exact behaviour_iff R D b

 theorem frame_terminal_iff (R : NativeResult → Prop) (D : Prop) (r : NativeResult) :
    (∀ d, ¬ Step .spec (coreHost R D) (config (.frame r)) d) ↔ ¬ CallerStart.VoidResult r := by
  constructor
  · intro h hv
    exact h _ ((frame_step_iff r _).mpr ⟨hv, rfl⟩)
  · intro hv d hd
    exact hv ((frame_step_iff r d).mp hd).1

 theorem host_blocked_iff (R : NativeResult → Prop) (D : Prop) :
    (∀ d, ¬ Step .spec (coreHost R D) (config .host) d) ↔ (∀ r, ¬ R r) ∧ ¬ D := by
  constructor
  · intro h
    exact ⟨fun r hr => h _ ((host_step_iff R D _).mpr (.inl ⟨r, hr, rfl⟩)),
      fun hd => h _ ((host_step_iff R D _).mpr (.inr ⟨hd, rfl⟩))⟩
  · rintro ⟨hr, hd⟩ d hs
    rcases (host_step_iff R D d).mp hs with ⟨r, h, _⟩ | ⟨h, _⟩
    · exact hr r h
    · exact hd h

 theorem returns_void_iff (R : NativeResult → Prop) (D : Prop) :
    CallerStart.ReturnsVoid (runtimeHost R D) () prepared.store ↔ ∀ r, R r → CallerStart.VoidResult r := by
  constructor
  · intro h r hr
    exact h _ r ⟨rfl, rfl, hr⟩
  · intro h t r hr
    exact h r hr.2.2

 theorem no_frame_blocks_iff (R : NativeResult → Prop) (D : Prop) :
    (∀ r, R r → ∃ d, Step .spec (coreHost R D) (config (.frame r)) d) ↔
      ∀ r, R r → CallerStart.VoidResult r := by
  constructor
  · intro h r hr
    obtain ⟨d, hd⟩ := h r hr
    exact ((frame_step_iff r d).mp hd).1
  · intro h r hr
    exact ⟨_, (frame_step_iff r _).mpr ⟨h r hr, rfl⟩⟩

 theorem behaviour_iff_of_void (R : NativeResult → Prop) (D : Prop)
    (hv : ∀ r, R r → CallerStart.VoidResult r) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (coreHost R D) entry ↔
      (∃ r, R r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D) := by
  rw [behaviour_iff]
  constructor
  · rintro (⟨r, hr, _, hb⟩ | hd)
    · exact .inl ⟨r, hr, hb⟩
    · exact .inr hd
  · rintro (⟨r, hr, hb⟩ | hd)
    · exact .inl ⟨r, hr, hv r hr, hb⟩
    · exact .inr hd

 theorem terminal_cases (R : NativeResult → Prop) (D : Prop) {c : Config Unit}
    (hr : Steps .spec (coreHost R D) entry c)
    (ht : ∀ d, ¬ Step .spec (coreHost R D) c d) :
    (c = config .host ∧ (∀ r, ¬ R r) ∧ ¬ D) ∨
    (∃ r, R r ∧ ¬ CallerStart.VoidResult r ∧ c = config (.frame r)) ∨
    (∃ r, R r ∧ CallerStart.VoidResult r ∧ c = config (.done r)) := by
  obtain ⟨p, rfl, hp⟩ := reachable R D hr
  cases p with
  | start => exact False.elim (ht _ (start_step _))
  | invoke => exact False.elim (ht _ (invoke_step _))
  | call => exact False.elim (ht _ (call_step _))
  | host => exact .inl ⟨rfl, (host_blocked_iff R D).mp ht⟩
  | label r => exact False.elim (ht _ (label_step _ r))
  | frame r => exact .inr (.inl ⟨r, hp, (frame_terminal_iff R D r).mp ht, rfl⟩)
  | done r => exact .inr (.inr ⟨r, hp.1, hp.2, rfl⟩)
end Silmaril.Wasm.V1.SOS.CallerTransport.Proofs

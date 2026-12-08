module
public import Silmaril.Wasm.V1.SOS.MutationClassification.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.MutationClassification.Proofs
open Silmaril.Wasm.Execution.Core
open HostMutation (coreHost)

 theorem callout_step_iff (A D : Prop) (d : Config Unit) :
    Step .spec (coreHost A D) (HostTransport.callout CallerTransport.store CallerTransport.frame) d ↔
      (A ∧ d = ⟨after, CallerTransport.frame, [.trap]⟩) ∨
      (D ∧ d = HostTransport.callout CallerTransport.store CallerTransport.frame) := by
  constructor
  · intro h
    obtain ⟨vs₁, vs₂, ps, rs, hv, _, _, ho⟩ := h.callRef_host_inv (vs := []) (a := 0)
      (fi := HostTransport.hostFunction) (hh := ()) (by trivial) rfl rfl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv.symm
    rcases ho with ⟨s, r, ⟨_, rfl, rfl, ha⟩, he⟩ | ⟨⟨_, hd⟩, he⟩
    · exact .inl ⟨ha, he⟩
    · exact .inr ⟨hd, he⟩
  · rintro (⟨ha, rfl⟩ | ⟨hd, rfl⟩)
    · exact .callRefHost (r := .trap) (vs := []) (ps := .nil) (rs := .nil) (fi := HostTransport.hostFunction)
        (by trivial) rfl (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
        ⟨rfl, rfl, rfl, ha⟩
    · exact .callRefHostDiv (vs := []) (ps := .nil) (rs := .nil) (fi := HostTransport.hostFunction)
        (by trivial) rfl (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl ⟨rfl, hd⟩

 theorem host_step_iff (A D : Prop) (d : Config Unit) :
    Step .spec (coreHost A D) (config .host) d ↔ (A ∧ d = config .label) ∨ (D ∧ d = config .host) := by
  constructor
  · intro h
    obtain ⟨s, f, code, hi, hd⟩ := CallerTransport.host_context_inv h
    rcases (callout_step_iff A D _).mp hi with ⟨ha, he⟩ | ⟨hD, he⟩
    · cases he; exact .inl ⟨ha, hd⟩
    · cases he; exact .inr ⟨hD, hd⟩
  · rintro (⟨ha, rfl⟩ | ⟨hd, rfl⟩)
    · exact .ctxtFrame (.ctxtLabel ((callout_step_iff A D _).mpr (.inl ⟨ha, rfl⟩)))
    · exact HostMutation.divergence_self_step A D hd

 theorem label_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host (config .label) d) : d = config .frame := by
  obtain ⟨s, f, code, hs, hd⟩ := Termination.frame_label_inv h
  rcases hs.label_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, he⟩
  · exact False.elim (Step.result_stuck .trap hi)
  · rw [CallerTransport.label_result_exit (r := .trap) hx] at he
    cases he
    exact hd

 theorem frame_successor {host : HostSemantics Unit} {d : Config Unit}
    (h : Step .spec host (config .frame) d) : d = config .done := by
  rcases h.frame_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, hd⟩
  · exact False.elim (Step.result_stuck .trap hi)
  · rw [(CallerTransport.frame_result_exit (r := .trap) hx).1] at hd
    exact hd

 theorem next (A D : Prop) {p : Phase} {d : Config Unit}
    (h : Step .spec (coreHost A D) (config p) d) :
    ∃ q, d = config q ∧ (Admitted A p → Admitted A q) ∧ (rank q < rank p ∨ D) := by
  cases p with
  | start => exact ⟨.invoke, CallerTransport.start_successor h, id, .inl (by decide)⟩
  | invoke => exact ⟨.call, CallerTransport.invoke_successor h, id, .inl (by decide)⟩
  | call => exact ⟨.host, CallerTransport.call_successor h, id, .inl (by decide)⟩
  | host =>
    rcases (host_step_iff A D _).mp h with ⟨ha, he⟩ | ⟨hd, he⟩
    · exact ⟨.label, he, fun _ => ha, .inl (by decide)⟩
    · exact ⟨.host, he, id, .inr hd⟩
  | label => exact ⟨.frame, label_successor h, id, .inl (by decide)⟩
  | frame => exact ⟨.done, frame_successor h, id, .inl (by decide)⟩
  | done => exact False.elim (Step.result_stuck .trap h)

 theorem reachable (A D : Prop) {c : Config Unit}
    (h : Steps .spec (coreHost A D) (config .start) c) : ∃ p, c = config p ∧ Admitted A p := by
  induction h with
  | refl => exact ⟨.start, rfl, trivial⟩
  | tail _ hs ih =>
    obtain ⟨p, rfl, hp⟩ := ih
    obtain ⟨q, he, hq, _⟩ := next A D hs
    exact ⟨q, he, hq hp⟩

 theorem no_divergence (A D : Prop) (hn : ¬ D) (p : Phase) : ¬ Diverges .spec (coreHost A D) (config p) := by
  have aux : ∀ k p, rank p = k → ¬ Diverges .spec (coreHost A D) (config p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp hd
      obtain ⟨d, hs, hd⟩ := hd.unfold
      obtain ⟨q, he, _, hr | hD⟩ := next A D hs
      · rw [he] at hd
        exact ih (rank q) (by omega) q rfl hd
      · exact hn hD
  exact aux (rank p) p rfl

 theorem divergence_iff (A D : Prop) : Diverges .spec (coreHost A D) (config .start) ↔ D := by
  constructor
  · intro hd
    by_contra hn
    exact no_divergence A D hn .start hd
  · intro hd
    obtain ⟨c, hc, hh⟩ := HostMutation.transported_divergence A D hd
    change Diverges .spec (coreHost A D) CallerTransport.entry
    exact CallerTransport.instantiate_inv hc ▸ hh

 theorem result_phase {p : Phase} {res : Result} (hc : (config p).code = res.toAdmin) :
    p = .done ∧ res = .trap := by
  cases p with
  | done =>
    change (Result.trap).toAdmin = res.toAdmin at hc
    exact ⟨rfl, (HostTransport.result_admin_inj hc).symm⟩
  | start | invoke | call | host | label | frame =>
    have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
    cases res <;> simp [config, CallerTransport.config, CallerTransport.wrap, HostTransport.callout,
      Result.toAdmin, Silmaril.Wasm.SingleThreaded.Det.fnv_vals,
      Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

 theorem finishes_only (A D : Prop) {d : Config Unit} {res : Result}
    (h : Entry.Finishes .spec (coreHost A D) (config .start) d res) :
    A ∧ d = config .done ∧ res = .trap := by
  obtain ⟨p, rfl, hp⟩ := reachable A D h.1
  obtain ⟨rfl, he⟩ := result_phase h.2
  exact ⟨hp, rfl, he⟩

 theorem finishes_iff (A D : Prop) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec (coreHost A D) (config .start) d res ↔ A ∧ d = config .done ∧ res = .trap := by
  constructor
  · exact finishes_only A D
  · rintro ⟨ha, rfl, rfl⟩
    obtain ⟨c, d, hc, hf, _⟩ := HostMutation.transported A D ha
    rw [CallerTransport.instantiate_inv hc] at hf
    obtain ⟨_, he, _⟩ := finishes_only A D hf
    exact he ▸ hf

 theorem behaviour_iff (A D : Prop) (b : Behaviour Val) :
    b ∈ behavioursOf .spec (coreHost A D) (config .start) ↔
      (b = .traps ∧ A) ∨ (b = .diverges ∧ D) := by
  constructor
  · rintro (⟨d, res, hs, hc, hb⟩ | ⟨hb, hd⟩)
    · obtain ⟨ha, _, rfl⟩ := (finishes_iff A D d res).mp ⟨hs, hc⟩
      exact .inl ⟨hb, ha⟩
    · exact .inr ⟨hb, (divergence_iff A D).mp hd⟩
  · rintro (⟨rfl, ha⟩ | ⟨rfl, hd⟩)
    · have hf := (finishes_iff A D (config .done) .trap).mpr ⟨ha, rfl, rfl⟩
      exact mem_behavioursOf hf.1 hf.2
    · exact .inr ⟨rfl, (divergence_iff A D).mpr hd⟩

 theorem post_reply_step {host : HostSemantics Unit} {p : Phase} {d : Config Unit}
    (hp : p = .label ∨ p = .frame ∨ p = .done) (h : Step .spec host (config p) d) :
    d.store = after ∧ d.frame = CallerTransport.frame ∧ (d = config .frame ∨ d = config .done) := by
  rcases hp with rfl | rfl | rfl
  · rw [label_successor h]; exact ⟨rfl, rfl, .inl rfl⟩
  · rw [frame_successor h]; exact ⟨rfl, rfl, .inr rfl⟩
  · exact False.elim (Step.result_stuck .trap h)

 theorem instantiated_finishes_iff (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c)
    (d : Config Unit) (res : Result) :
    Entry.Finishes .spec (coreHost A D) c d res ↔ A ∧ d = config .done ∧ res = .trap := by
  rw [CallerTransport.instantiate_inv hc]
  exact finishes_iff A D d res

 theorem instantiated_projection (A D : Prop) {c d : Config Unit} {res : Result}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c)
    (hf : Entry.Finishes .spec (coreHost A D) c d res) :
    A ∧ res = .trap ∧ d.store = after ∧ d.frame = CallerTransport.frame ∧
      HostMutation.projection d.store = [(.var, HostMutation.global.value.toCore)] ∧
      d.store.funcs.length = 2 ∧ d.store ≠ CallerTransport.store := by
  obtain ⟨ha, rfl, rfl⟩ := (instantiated_finishes_iff A D hc d res).mp hf
  exact ⟨ha, rfl, rfl, rfl, rfl, rfl, HostMutation.mutation_nontrivial rfl⟩

 theorem instantiated_divergence_iff (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    Diverges .spec (coreHost A D) c ↔ D := by
  rw [CallerTransport.instantiate_inv hc]
  exact divergence_iff A D

 theorem instantiated_behaviours (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    behavioursOf .spec (coreHost A D) c = {b | (b = .traps ∧ A) ∨ (b = .diverges ∧ D)} := by
  rw [CallerTransport.instantiate_inv hc]
  ext b
  exact behaviour_iff A D b

 theorem native_result_iff (A D : Prop) (res : Result) :
    (∃ d, Entry.Finishes .spec (coreHost A D) (config .start) d res) ↔
      ∃ r, V1.Execution.Instantiation (HostMutation.runtimeHost A D) HostTransport.nativeStore
        CallerStart.sourceModule [.func ⟨0⟩] HostMutation.after
        (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r ∧ res = r.toCore := by
  constructor
  · rintro ⟨d, hf⟩
    obtain ⟨ha, _, rfl⟩ := finishes_only A D hf
    exact ⟨.trap, (HostMutation.native_iff A D).mpr ha, rfl⟩
  · rintro ⟨r, hi, he⟩
    have hh := (CallerStart.instantiation_iff (HostMutation.runtimeHost A D) HostTransport.nativeStore
      HostMutation.after ⟨0⟩ () rfl _ r).mp hi
    obtain ⟨_, _, rfl, ha⟩ := hh.2.1
    subst res
    exact ⟨_, (finishes_iff A D (config .done) .trap).mpr ⟨ha, rfl, rfl⟩⟩

 theorem native_divergence_iff (A D : Prop) :
    Diverges .spec (coreHost A D) (config .start) ↔
      V1.Execution.InstantiationDiverges (HostMutation.runtimeHost A D) HostTransport.nativeStore
        CallerStart.sourceModule [.func ⟨0⟩] := by
  rw [divergence_iff, CallerStart.instantiation_diverges_iff (HostMutation.runtimeHost A D)
    HostTransport.nativeStore ⟨0⟩ () rfl]
  simp [HostMutation.runtimeHost]

 theorem host_blocked_iff (A D : Prop) :
    (∀ d, ¬ Step .spec (coreHost A D) (config .host) d) ↔ ¬ A ∧ ¬ D := by
  constructor
  · intro ht
    exact ⟨fun ha => ht _ ((host_step_iff A D _).mpr (.inl ⟨ha, rfl⟩)),
      fun hd => ht _ ((host_step_iff A D _).mpr (.inr ⟨hd, rfl⟩))⟩
  · rintro ⟨ha, hd⟩ d hs
    rcases (host_step_iff A D d).mp hs with ⟨hh, _⟩ | ⟨hh, _⟩
    · exact ha hh
    · exact hd hh

 theorem instantiated_native_result_iff (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c) (res : Result) :
    (∃ d, Entry.Finishes .spec (coreHost A D) c d res) ↔
      ∃ r, V1.Execution.Instantiation (HostMutation.runtimeHost A D) HostTransport.nativeStore
        CallerStart.sourceModule [.func ⟨0⟩] HostMutation.after
        (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r ∧ res = r.toCore := by
  rw [CallerTransport.instantiate_inv hc]
  exact native_result_iff A D res

 theorem instantiated_native_divergence_iff (A D : Prop) {c : Config Unit}
    (hc : Instantiate .spec (coreHost A D) HostTransport.coreStore CallerTransport.source [.func 0] c) :
    Diverges .spec (coreHost A D) c ↔
      V1.Execution.InstantiationDiverges (HostMutation.runtimeHost A D) HostTransport.nativeStore
        CallerStart.sourceModule [.func ⟨0⟩] := by
  rw [CallerTransport.instantiate_inv hc]
  exact native_divergence_iff A D

 theorem post_reply_no_divergence (A D : Prop) {p : Phase}
    (hp : p = .label ∨ p = .frame ∨ p = .done) : ¬ Diverges .spec (coreHost A D) (config p) := by
  have hd : ¬ Diverges .spec (coreHost A D) (config .done) := by
    intro h
    obtain ⟨d, hs, _⟩ := h.unfold
    exact Step.result_stuck .trap hs
  have hf : ¬ Diverges .spec (coreHost A D) (config .frame) := by
    intro h
    obtain ⟨d, hs, hh⟩ := h.unfold
    exact hd (frame_successor hs ▸ hh)
  rcases hp with rfl | rfl | rfl
  · intro h
    obtain ⟨d, hs, hh⟩ := h.unfold
    exact hf (label_successor hs ▸ hh)
  · exact hf
  · exact hd
end Silmaril.Wasm.V1.SOS.MutationClassification.Proofs

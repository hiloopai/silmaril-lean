module
public import Silmaril.Wasm.V1.SOS.CallerPolicy.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerPolicy.Proofs
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit} {R : Replies} {D : Prop}

 theorem callout_step_iff (ha : Adequate host R D) (d : Config Unit) :
    Step .spec host (HostTransport.callout CallerTransport.store CallerTransport.frame) d ↔
      (∃ t q, R q t ∧ d = ⟨t, CallerTransport.frame, q.toCore.toAdmin⟩) ∨
      (D ∧ d = HostTransport.callout CallerTransport.store CallerTransport.frame) := by
  constructor
  · intro h
    obtain ⟨vs₁, vs₂, ps, rs, hv, _, _, ho⟩ := h.callRef_host_inv (vs := []) (a := 0)
      (fi := HostTransport.hostFunction) (hh := ()) (by trivial) rfl rfl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv.symm
    rcases ho with ⟨s, r, hh, he⟩ | ⟨hh, he⟩
    · obtain ⟨q, hq, rfl⟩ := (ha.returned s r).mp hh
      exact .inl ⟨s, q, hq, he⟩
    · exact .inr ⟨ha.diverged.mp hh, he⟩
  · rintro (⟨t, q, hq, rfl⟩ | ⟨hd, rfl⟩)
    · exact .callRefHost (r := q.toCore) (vs := []) (ps := .nil) (rs := .nil) (fi := HostTransport.hostFunction)
        (by trivial) rfl (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
        ((ha.returned _ _).mpr ⟨q, hq, rfl⟩)
    · exact .callRefHostDiv (vs := []) (ps := .nil) (rs := .nil) (fi := HostTransport.hostFunction)
        (by trivial) rfl (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl (ha.diverged.mpr hd)

 theorem host_step_iff (ha : Adequate host R D) (d : Config Unit) :
    Step .spec host (config .host) d ↔
      (∃ t q, R q t ∧ d = config (.label t q)) ∨ (D ∧ d = config .host) := by
  constructor
  · intro h
    obtain ⟨s, f, code, hi, hd⟩ := CallerTransport.host_context_inv h
    rcases (callout_step_iff ha _).mp hi with ⟨t, q, hq, he⟩ | ⟨hD, he⟩
    · cases he; exact .inl ⟨_, q, hq, hd⟩
    · cases he; exact .inr ⟨hD, hd⟩
  · rintro (⟨t, q, hq, rfl⟩ | ⟨hd, rfl⟩)
    · exact .ctxtFrame (.ctxtLabel ((callout_step_iff ha _).mpr (.inl ⟨t, q, hq, rfl⟩)))
    · exact .ctxtFrame (.ctxtLabel ((callout_step_iff ha _).mpr (.inr ⟨hd, rfl⟩)))

 theorem label_successor {t : Store Unit} {r : NativeResult} {d : Config Unit}
    (h : Step .spec host (config (.label t r)) d) : d = config (.frame t r) := by
  obtain ⟨s, f, code, hs, hd⟩ := Termination.frame_label_inv h
  rcases hs.label_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, he⟩
  · exact False.elim (Step.result_stuck r.toCore hi)
  · rw [CallerTransport.label_result_exit hx] at he
    cases he
    exact hd

 theorem frame_step_iff (t : Store Unit) (r : NativeResult) (d : Config Unit) :
    Step .spec host (config (.frame t r)) d ↔ CallerStart.VoidResult r ∧ d = config (.done t r) := by
  constructor
  · intro h
    rcases h.frame_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, hd⟩
    · exact False.elim (Step.result_stuck r.toCore hi)
    · obtain ⟨he, hv⟩ := CallerTransport.frame_result_exit hx
      rw [he] at hd
      exact ⟨hv, hd⟩
  · rintro ⟨hv, rfl⟩
    cases r with
    | trap => exact .trapFrame
    | values vs => have hz : vs = [] := hv; subst vs; exact .frameVals (vs := []) rfl

 theorem next (ha : Adequate host R D) {p : Phase} {d : Config Unit}
    (h : Step .spec host (config p) d) :
    ∃ q, d = config q ∧ (Admitted R p → Admitted R q) ∧ (rank q < rank p ∨ D) := by
  cases p with
  | start => exact ⟨.invoke, CallerTransport.start_successor h, id, .inl (by decide)⟩
  | invoke => exact ⟨.call, CallerTransport.invoke_successor h, id, .inl (by decide)⟩
  | call => exact ⟨.host, CallerTransport.call_successor h, id, .inl (by decide)⟩
  | host =>
    rcases (host_step_iff ha _).mp h with ⟨t, r, hr, he⟩ | ⟨hd, he⟩
    · exact ⟨.label t r, he, fun _ => hr, .inl (by simp [rank])⟩
    · exact ⟨.host, he, id, .inr hd⟩
  | label t r => exact ⟨.frame t r, label_successor h, id, .inl (by simp [rank])⟩
  | frame t r =>
    obtain ⟨hv, he⟩ := (frame_step_iff t r _).mp h
    exact ⟨.done t r, he, fun hr => ⟨hr, hv⟩, .inl (by simp [rank])⟩
  | done t r => exact False.elim (Step.result_stuck r.toCore h)

 theorem reachable (ha : Adequate host R D) {c : Config Unit}
    (h : Steps .spec host (config .start) c) : ∃ p, c = config p ∧ Admitted R p := by
  induction h with
  | refl => exact ⟨.start, rfl, trivial⟩
  | tail _ hs ih =>
    obtain ⟨p, rfl, hp⟩ := ih
    obtain ⟨q, he, hq, _⟩ := next ha hs
    exact ⟨q, he, hq hp⟩

 theorem no_divergence (ha : Adequate host R D) (hn : ¬ D) (p : Phase) : ¬ Diverges .spec host (config p) := by
  have aux : ∀ k p, rank p = k → ¬ Diverges .spec host (config p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp hd
      obtain ⟨d, hs, hd⟩ := hd.unfold
      obtain ⟨q, he, _, hr | hD⟩ := next ha hs
      · rw [he] at hd
        exact ih (rank q) (by omega) q rfl hd
      · exact hn hD
  exact aux (rank p) p rfl

 theorem prefix_trace (host : HostSemantics Unit) : Steps .spec host (config .start) (config .host) := by
  let fi : FuncInst Unit := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) CallerStart.function.toLime)
  have h₁ : Step .spec host (config .start) (config .invoke) := .call (a := 1) (fi := fi) rfl rfl
  have h₂ : Step .spec host (config .invoke) (config .call) :=
    .callRefFunc (vs := []) (ps := .nil) (rs := .nil) (fi := fi) (code := CallerStart.function.toLime.toCore)
      (by trivial) rfl (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
  have h₃ : Step .spec host (config .call) (config .host) :=
    .ctxtFrame (.ctxtLabel (.call (a := 0) (fi := HostTransport.hostFunction) rfl rfl))
  exact (Relation.ReflTransGen.single h₁).trans
    ((Relation.ReflTransGen.single h₂).trans (Relation.ReflTransGen.single h₃))

 theorem divergence_iff (ha : Adequate host R D) : Diverges .spec host (config .start) ↔ D := by
  constructor
  · intro hd; by_contra hn; exact no_divergence ha hn .start hd
  · intro hd
    exact InfiniteTrace.of_steps (prefix_trace host)
      ⟨fun _ => config .host, rfl, fun _ => (host_step_iff ha _).mpr (.inr ⟨hd, rfl⟩)⟩

 theorem raw_trace (ha : Adequate host R D) (t : Store Unit) (r : NativeResult) (hr : R r t) :
    Steps .spec host (config .start) (config (.frame t r)) := by
  have hl : Step .spec host (config (.label t r)) (config (.frame t r)) := by
    cases r with
    | trap => exact .ctxtFrame .trapLabel
    | values vs => exact .ctxtFrame (.labelVals (vs := vs.map Silmaril.Wasm.Execution.Runtime.Value.toCore))
  exact (prefix_trace host).trans ((Relation.ReflTransGen.single ((host_step_iff ha _).mpr (.inl ⟨t, r, hr, rfl⟩))).trans
    (Relation.ReflTransGen.single hl))

 theorem result_phase {p : Phase} {res : Result} (hc : (config p).code = res.toAdmin) :
    ∃ t r, p = .done t r ∧ res = r.toCore := by
  cases p with
  | done t r => exact ⟨t, r, rfl, (HostTransport.result_admin_inj hc).symm⟩
  | start | invoke | call | host | label t r | frame t r =>
    have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
    cases res <;> simp [config, CallerTransport.config, CallerTransport.wrap, HostTransport.callout,
      Result.toAdmin, Silmaril.Wasm.SingleThreaded.Det.fnv_vals,
      Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

 theorem finishes_iff (ha : Adequate host R D) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host (config .start) d res ↔
      ∃ t r, R r t ∧ CallerStart.VoidResult r ∧ d = config (.done t r) ∧ res = r.toCore := by
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨p, rfl, hp⟩ := reachable ha hs
    obtain ⟨t, r, rfl, he⟩ := result_phase hc
    exact ⟨t, r, hp.1, hp.2, rfl, he⟩
  · rintro ⟨t, r, hr, hv, rfl, rfl⟩
    exact ⟨(raw_trace ha t r hr).trans
      (Relation.ReflTransGen.single ((frame_step_iff t r _).mpr ⟨hv, rfl⟩)), rfl⟩

 theorem behaviour_iff (ha : Adequate host R D) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (config .start) ↔
      (∃ t r, R r t ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D) := by
  constructor
  · rintro (⟨d, res, hs, hc, hb⟩ | ⟨hb, hd⟩)
    · obtain ⟨t, r, hr, hv, _, rfl⟩ := (finishes_iff ha d res).mp ⟨hs, hc⟩
      exact .inl ⟨t, r, hr, hv, hb⟩
    · exact .inr ⟨hb, (divergence_iff ha).mp hd⟩
  · rintro (⟨t, r, hr, hv, rfl⟩ | ⟨rfl, hd⟩)
    · obtain ⟨hs, hc⟩ := (finishes_iff ha _ _).mpr ⟨t, r, hr, hv, rfl, rfl⟩
      exact mem_behavioursOf hs hc
    · exact .inr ⟨rfl, (divergence_iff ha).mpr hd⟩

 theorem frame_blocked_iff (t : Store Unit) (r : NativeResult) :
    (∀ d, ¬ Step .spec host (config (.frame t r)) d) ↔ ¬ CallerStart.VoidResult r := by
  constructor
  · intro h hv; exact h _ ((frame_step_iff t r _).mpr ⟨hv, rfl⟩)
  · intro hv d hs; exact hv ((frame_step_iff t r d).mp hs).1

 theorem host_blocked_iff (ha : Adequate host R D) :
    (∀ d, ¬ Step .spec host (config .host) d) ↔ (∀ t r, ¬ R r t) ∧ ¬ D := by
  constructor
  · intro h
    exact ⟨fun t r hr => h _ ((host_step_iff ha _).mpr (.inl ⟨t, r, hr, rfl⟩)),
      fun hd => h _ ((host_step_iff ha _).mpr (.inr ⟨hd, rfl⟩))⟩
  · rintro ⟨hr, hd⟩ d hs
    rcases (host_step_iff ha d).mp hs with ⟨t, r, hh, _⟩ | ⟨hh, _⟩
    · exact hr t r hh
    · exact hd hh

 theorem no_frame_blocks_iff :
    (∀ t r, R r t → ∃ d, Step .spec host (config (.frame t r)) d) ↔
      ∀ t r, R r t → CallerStart.VoidResult r := by
  constructor
  · intro h t r hr; obtain ⟨d, hd⟩ := h t r hr; exact ((frame_step_iff t r d).mp hd).1
  · intro h t r hr; exact ⟨_, (frame_step_iff t r _).mpr ⟨h t r hr, rfl⟩⟩

 theorem instantiated_finishes_iff (ha : Adequate host R D) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host c d res ↔
      ∃ t r, R r t ∧ CallerStart.VoidResult r ∧ d = config (.done t r) ∧ res = r.toCore := by
  rw [CallerTransport.instantiate_inv hc]
  exact finishes_iff ha d res

 theorem instantiated_behaviours (ha : Adequate host R D) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c) :
    behavioursOf .spec host c =
      {b | (∃ t r, R r t ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨ (b = .diverges ∧ D)} := by
  rw [CallerTransport.instantiate_inv hc]
  ext b
  exact behaviour_iff ha b

 theorem instantiated_divergence_iff (ha : Adequate host R D) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c) : Diverges .spec host c ↔ D := by
  rw [CallerTransport.instantiate_inv hc]
  exact divergence_iff ha

 theorem projected_finish (ha : Adequate host R D) {N : NativeReplies} (hs : ReplySound R N)
    {c d : Config Unit} {res : Result}
    (hc : Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c)
    (hf : Entry.Finishes .spec host c d res) :
    ∃ n r, N r n ∧ CallerStart.VoidResult r ∧ StoreRel n d.store ∧
      d.frame = CallerTransport.frame ∧ res = r.toCore := by
  obtain ⟨t, r, hr, hv, rfl, he⟩ := (instantiated_finishes_iff ha hc d res).mp hf
  obtain ⟨n, hn, hp⟩ := hs r t hr
  exact ⟨n, r, hn, hv, hp, rfl, he⟩

 theorem transported_return {src : V1.Execution.HostSemantics Unit}
    {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} {N : NativeReplies}
    (hn : NativeAdequate src N D)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (n : V1.Execution.Store Unit) (r : NativeResult) (hr : N r n) (hv : CallerStart.VoidResult r) :
    ∃ c d, Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c ∧
      Entry.Finishes .spec host c d r.toCore ∧ StoreRel n d.store := by
  have hi := (CallerStart.instantiation_iff src HostTransport.nativeStore n ⟨0⟩ () rfl
    (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r).mpr ⟨rfl, (hn.returned n r).mpr hr, hv⟩
  obtain ⟨c, d, hi, hs, ho, hp, _⟩ := (hi.toLime hl).toCore hc CallerTransport.bounds
  exact ⟨c, d, hi, ⟨hs, ho⟩, hp⟩

 theorem native_result_iff (ha : Adequate host R D) {N : NativeReplies}
    {src : V1.Execution.HostSemantics Unit} {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    (hn : NativeAdequate src N D) (hs : ReplySound R N)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (res : Result) :
    (∃ d, Entry.Finishes .spec host (config .start) d res) ↔
      ∃ n r, V1.Execution.Instantiation src HostTransport.nativeStore CallerStart.sourceModule [.func ⟨0⟩]
        n (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) r ∧ res = r.toCore := by
  constructor
  · rintro ⟨d, hf⟩
    obtain ⟨t, r, hr, hv, _, he⟩ := (finishes_iff ha d res).mp hf
    obtain ⟨n, hN, _⟩ := hs r t hr
    exact ⟨n, r, (CallerStart.instantiation_iff src HostTransport.nativeStore n ⟨0⟩ () rfl _ r).mpr
      ⟨rfl, (hn.returned n r).mpr hN, hv⟩, he⟩
  · rintro ⟨n, r, hi, rfl⟩
    obtain ⟨c, d, hci, hp, ho, _, _⟩ := (hi.toLime hl).toCore hc CallerTransport.bounds
    rw [CallerTransport.instantiate_inv hci] at hp
    exact ⟨d, hp, ho⟩

 theorem native_divergence_iff (ha : Adequate host R D) {N : NativeReplies}
    {src : V1.Execution.HostSemantics Unit} (hn : NativeAdequate src N D) :
    Diverges .spec host (config .start) ↔ V1.Execution.InstantiationDiverges src HostTransport.nativeStore
      CallerStart.sourceModule [.func ⟨0⟩] := by
  rw [divergence_iff ha, CallerStart.instantiation_diverges_iff src HostTransport.nativeStore ⟨0⟩ () rfl]
  exact hn.diverged.symm

 theorem post_reply_step (t : Store Unit) (r : NativeResult) {p : Phase} {d : Config Unit}
    (hp : p = .label t r ∨ p = .frame t r ∨ p = .done t r) (h : Step .spec host (config p) d) :
    d.store = t ∧ d.frame = CallerTransport.frame ∧ (d = config (.frame t r) ∨ d = config (.done t r)) := by
  rcases hp with rfl | rfl | rfl
  · rw [label_successor h]; exact ⟨rfl, rfl, .inl rfl⟩
  · rw [((frame_step_iff t r _).mp h).2]; exact ⟨rfl, rfl, .inr rfl⟩
  · exact False.elim (Step.result_stuck r.toCore h)

 theorem post_reply_no_divergence (t : Store Unit) (r : NativeResult) {p : Phase}
    (hp : p = .label t r ∨ p = .frame t r ∨ p = .done t r) : ¬ Diverges .spec host (config p) := by
  have hd : ¬ Diverges .spec host (config (.done t r)) := by
    intro h; obtain ⟨d, hs, _⟩ := h.unfold; exact Step.result_stuck r.toCore hs
  have hf : ¬ Diverges .spec host (config (.frame t r)) := by
    intro h; obtain ⟨d, hs, hh⟩ := h.unfold; exact hd (((frame_step_iff t r d).mp hs).2 ▸ hh)
  rcases hp with rfl | rfl | rfl
  · intro h; obtain ⟨d, hs, hh⟩ := h.unfold; exact hf (label_successor hs ▸ hh)
  · exact hf
  · exact hd

 theorem allowed_post_preserves {src : V1.Execution.HostSemantics Unit}
    {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} {N : NativeReplies}
    (hn : NativeAdequate src N D)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (n : V1.Execution.Store Unit) (r : NativeResult) (hr : N r n) :
    Silmaril.Wasm.Lime1.Execution.StoreWF (n.mapCode V1.Func.toLime) ∧
      Silmaril.Wasm.Lime1.Execution.StoreExt (CallerTransport.prepared.store.mapCode V1.Func.toLime)
        (n.mapCode V1.Func.toLime) := by
  have hh := hl () CallerTransport.prepared.store [] (.returned n r) ((hn.returned n r).mpr hr)
  exact hc.1 () _ [] _ r hh HostMutation.allocated_wf

 theorem transported_divergence {src : V1.Execution.HostSemantics Unit}
    {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} {N : NativeReplies}
    (hn : NativeAdequate src N D)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (hd : D) :
    ∃ c, Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c ∧ Diverges .spec host c := by
  have hi := (CallerStart.instantiation_diverges_iff src HostTransport.nativeStore ⟨0⟩ () rfl).mpr (hn.diverged.mpr hd)
  exact (V1.Execution.instantiationDiverges_toLime hl hi).toCore hc CallerTransport.bounds

 theorem terminal_cases (ha : Adequate host R D) {c : Config Unit}
    (hr : Steps .spec host (config .start) c) (ht : ∀ d, ¬ Step .spec host c d) :
    (c = config .host ∧ (∀ t r, ¬ R r t) ∧ ¬ D) ∨
    (∃ t r, R r t ∧ ¬ CallerStart.VoidResult r ∧ c = config (.frame t r)) ∨
    (∃ t r, R r t ∧ CallerStart.VoidResult r ∧ c = config (.done t r)) := by
  obtain ⟨p, rfl, hp⟩ := reachable ha hr
  let fi : FuncInst Unit := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) CallerStart.function.toLime)
  cases p with
  | start => exact False.elim (ht _ (.call (a := 1) (fi := fi) rfl rfl))
  | invoke => exact False.elim (ht _ (.callRefFunc (vs := []) (ps := .nil) (rs := .nil) (fi := fi)
      (code := CallerStart.function.toLime.toCore) (by trivial) rfl
      (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl))
  | call => exact False.elim (ht _ (.ctxtFrame (.ctxtLabel (.call (a := 0) (fi := HostTransport.hostFunction) rfl rfl))))
  | host => exact .inl ⟨rfl, (host_blocked_iff ha).mp ht⟩
  | label t r =>
    have hs : Step .spec host (config (.label t r)) (config (.frame t r)) := by
      cases r with
      | trap => exact .ctxtFrame .trapLabel
      | values vs => exact .ctxtFrame (.labelVals (vs := vs.map Silmaril.Wasm.Execution.Runtime.Value.toCore))
    exact False.elim (ht _ hs)
  | frame t r => exact .inr (.inl ⟨t, r, hp, (frame_blocked_iff t r).mp ht, rfl⟩)
  | done t r => exact .inr (.inr ⟨t, r, hp.1, hp.2, rfl⟩)

 theorem projected_finishes_iff (ha : Adequate host R D) {X : Type} (project : Store Unit → X)
    {c : Config Unit} (hc : Instantiate .spec host HostTransport.coreStore CallerTransport.source [.func 0] c)
    (x : X) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ project d.store = x) ↔
      ∃ t r, R r t ∧ CallerStart.VoidResult r ∧ project t = x ∧ res = r.toCore := by
  constructor
  · rintro ⟨d, hf, hp⟩
    obtain ⟨t, r, hr, hv, rfl, he⟩ := (instantiated_finishes_iff ha hc d res).mp hf
    exact ⟨t, r, hr, hv, hp, he⟩
  · rintro ⟨t, r, hr, hv, hp, he⟩
    exact ⟨_, (instantiated_finishes_iff ha hc _ res).mpr ⟨t, r, hr, hv, rfl, he⟩, hp⟩
end Silmaril.Wasm.V1.SOS.CallerPolicy.Proofs

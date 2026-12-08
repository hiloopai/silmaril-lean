module
public import Silmaril.Wasm.V1.SOS.SequentialRaw.Defs
import Silmaril.Proofs.Wasm.V1.SOS.SequentialRawExit
import Silmaril.Proofs.Wasm.V1.SOS.SequentialRawNative
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit} {F : Values → Store Unit → Prop} {T : Store Unit → Prop}
  {G : Store Unit → NativeResult → Store Unit → Prop} {D₀ : Prop} {D₁ : Store Unit → Prop}

 theorem start_inv {d : Config Unit} (h : Step .spec host (config .start) d) : d = config .invoke :=
  h.call_inv_of (a := 1) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) SequentialStart.function.toLime)) rfl rfl

 theorem invoke_inv {d : Config Unit} (h : Step .spec host (config .invoke) d) : d = config .firstCall :=
  h.callRef_wasm_inv_exact (vs := []) (a := 1)
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) SequentialStart.function.toLime))
    (code := SequentialStart.function.toLime.toCore) (by trivial) rfl rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl

 theorem call_inv (s : Store Unit) (p : List Val) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) {d : Config Unit}
    (h : Step .spec host (wrap s (vals p ++ call :: tail)) d) : d = wrap s (vals p ++ (invoke ++ tail)) := by
  obtain ⟨t, f, code, hi, hd⟩ := busy_inv (p := p) (b := false) (tail := tail) h
  obtain ⟨a, fi, hm, hf', he⟩ := hi.call_vals_inv_seq
  have ha : a = 0 := by
    change some 0 = some a at hm
    exact (Option.some.inj hm).symm
  subst a
  rw [hf] at hf'
  cases hf'
  cases he
  simpa [frame, SequentialStart.frame, wrap, SequentialStart.wrap, invoke, SequentialStart.invoke,
    HostTransport.hostFunction] using hd

 theorem host_inv (s : Store Unit) (p : List Val) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) {d : Config Unit}
    (h : Step .spec host (wrap s (vals p ++ (invoke ++ tail))) d) :
    (∃ t r, host () s [] (.returned t r) ∧ d = wrap t (vals p ++ (r.toAdmin ++ tail))) ∨
    (host () s [] .diverged ∧ d = wrap s (vals p ++ (invoke ++ tail))) := by
  obtain ⟨t, f, code, hi, hd⟩ := busy_inv (p := p) (b := true) (tail := tail) h
  obtain ⟨vs₁, vs₂, ps, rs, hv, he, hn, ho⟩ := hi.callRef_host_inv_seq (vs := p) (a := 0)
    (fi := HostTransport.hostFunction) (hh := ()) (by trivial) hf rfl
  have hx := Validation.Expand.iff.mp he
  change (V1.FuncType.toDefType ⟨[], []⟩).expand? = some (.func ps rs) at hx
  rw [V1.FuncType.toDefType_expand] at hx
  cases hx
  have hz : vs₂ = [] := by
    change vs₂.length = 0 at hn
    simpa using hn
  subst vs₂
  simp only [List.append_nil] at hv
  subst vs₁
  rcases ho with ⟨t, r, hh, he⟩ | ⟨hh, he⟩
  · cases he
    refine .inl ⟨t, r, hh, ?_⟩
    simpa [frame, SequentialStart.frame, wrap, SequentialStart.wrap, List.append_assoc] using hd
  · cases he
    refine .inr ⟨hh, ?_⟩
    simpa [frame, SequentialStart.frame, wrap, SequentialStart.wrap, invoke, SequentialStart.invoke,
      vals, List.append_assoc] using hd

 theorem host_return (s t : Store Unit) (p : List Val) (tail : List Admin) (r : Result)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) (hh : host () s [] (.returned t r)) :
    Step .spec host (wrap s (vals p ++ (invoke ++ tail))) (wrap t (vals p ++ (r.toAdmin ++ tail))) := by
  have hb : Step .spec host ⟨s, frame, invoke⟩ ⟨t, frame, r.toAdmin⟩ :=
    .callRefHost (vs := []) (ps := .nil) (rs := .nil) (fi := HostTransport.hostFunction)
      (by trivial) hf (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl hh
  exact .ctxtFrame (.ctxtLabel (Sim.Step.vals_left (Sim.Step.append_right hb tail) p))

 theorem host_div (s : Store Unit) (p : List Val) (tail : List Admin)
    (hf : s.funcs[0]? = some HostTransport.hostFunction) (hh : host () s [] .diverged) :
    Step .spec host (wrap s (vals p ++ (invoke ++ tail))) (wrap s (vals p ++ (invoke ++ tail))) := by
  have hb : Step .spec host ⟨s, frame, invoke⟩ ⟨s, frame, invoke⟩ :=
    .callRefHostDiv (vs := []) (ps := .nil) (rs := .nil) (fi := HostTransport.hostFunction)
      (by trivial) hf (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl hh
  exact .ctxtFrame (.ctxtLabel (Sim.Step.vals_left (Sim.Step.append_right hb tail) p))

 theorem trap_inv (w : List Val) (t : Store Unit) {d : Config Unit}
    (h : Step .spec host (config (.trap w t)) d) :
    (∃ u, u.length < w.length ∧ d = config (.trap u t)) ∨
    (w = [] ∧ d = config (.frame t .trap)) := by
  obtain ⟨s', f', code, hi, hd⟩ := Termination.frame_label_inv h
  rcases hi.label_inv with ⟨s, f, body, hs, he⟩ | ⟨out, hx, he⟩
  · obtain ⟨u, hu, hn⟩ := Step.trap_vals_inv hs
    cases hu
    cases he
    exact .inl ⟨u, hn, hd⟩
  · obtain ⟨hw, rfl⟩ := trap_label_exit hx
    cases he
    exact .inr ⟨hw, hd⟩

 theorem first_host_iff (ha : Adequate host F T G D₀ D₁) (d : Config Unit) :
    Step .spec host (config .firstHost) d ↔
      (∃ p s, F p s ∧ d = config (.secondCall p s)) ∨
      (∃ t, T t ∧ d = config (.earlyTrap t)) ∨ (D₀ ∧ d = config .firstHost) := by
  constructor
  · intro h
    have hi : Step .spec host (wrap store (vals [] ++ (invoke ++ [call]))) d := by
      simpa [config, SequentialStart.config, vals] using h
    rcases host_inv store [] [call] rfl hi with ⟨t, r, hh, hd⟩ | ⟨hh, hd⟩
    · rcases (ha.first t r).mp hh with ⟨p, hp, rfl⟩ | ⟨ht, rfl⟩
      · exact .inl ⟨p, t, hp, by simpa [config, coreValues, Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin, vals] using hd⟩
      · exact .inr (.inl ⟨t, ht, by simpa [config, SequentialStart.config, vals, Result.toAdmin] using hd⟩)
    · exact .inr (.inr ⟨ha.firstDiv.mp hh, by simpa [config, SequentialStart.config, vals] using hd⟩)
  · rintro (⟨p, s, hp, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨hd, rfl⟩)
    · have hh := host_return store s [] [call] (.values (coreValues p)) rfl ((ha.first _ _).mpr (.inl ⟨p, hp, rfl⟩))
      simpa [config, SequentialStart.config, vals, Result.toAdmin] using hh
    · have hh := host_return store t [] [call] .trap rfl ((ha.first _ _).mpr (.inr ⟨ht, rfl⟩))
      simpa [config, SequentialStart.config, vals, Result.toAdmin] using hh
    · have hh := host_div store [] [call] rfl (ha.firstDiv.mpr hd)
      simpa [config, SequentialStart.config, vals] using hh

 theorem second_host_iff (ha : Adequate host F T G D₀ D₁) (p : Values) (s : Store Unit) (hp : F p s) (d : Config Unit) :
    Step .spec host (config (.secondHost p s)) d ↔
      (∃ t q, G s (.values q) t ∧ d = config (.label t (.values (p ++ q)))) ∨
      (∃ t, G s .trap t ∧ d = config (.trap (coreValues p) t)) ∨
      (D₁ s ∧ d = config (.secondHost p s)) := by
  constructor
  · intro h
    have hi : Step .spec host (wrap s (vals (coreValues p) ++ (invoke ++ []))) d := by
      simpa [config] using h
    rcases host_inv s (coreValues p) [] (ha.hostLookup p s hp) hi with ⟨t, r, hh, hd⟩ | ⟨hh, hd⟩
    · obtain ⟨q, hq, rfl⟩ := (ha.second p s hp t r).mp hh
      cases q with
      | values q =>
        exact .inl ⟨t, q, hq, by simpa [config, CallerPolicy.config, wrap, SequentialStart.wrap, frame, SequentialStart.frame,
          coreValues, Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin, vals, List.map_append] using hd⟩
      | trap => exact .inr (.inl ⟨t, hq, by simpa [config, Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin] using hd⟩)
    · exact .inr (.inr ⟨(ha.secondDiv p s hp).mp hh, by simpa [config] using hd⟩)
  · rintro (⟨t, q, hq, rfl⟩ | ⟨t, hq, rfl⟩ | ⟨hd, rfl⟩)
    · have hh := host_return s t (coreValues p) [] (.values (coreValues q)) (ha.hostLookup p s hp)
        ((ha.second p s hp _ _).mpr ⟨.values q, hq, rfl⟩)
      simpa [config, CallerPolicy.config, wrap, SequentialStart.wrap, frame, SequentialStart.frame,
        coreValues, Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin, vals, List.map_append] using hh
    · have hh := host_return s t (coreValues p) [] .trap (ha.hostLookup p s hp)
        ((ha.second p s hp _ _).mpr ⟨.trap, hq, rfl⟩)
      simpa [config, Result.toAdmin] using hh
    · have hh := host_div s (coreValues p) [] (ha.hostLookup p s hp) ((ha.secondDiv p s hp).mpr hd)
      simpa [config] using hh

 theorem first_call_inv {d : Config Unit} (h : Step .spec host (config .firstCall) d) : d = config .firstHost := by
  have hi : Step .spec host (wrap store (vals [] ++ call :: [call])) d := by
    simpa [config, SequentialStart.config, vals] using h
  simpa [config, SequentialStart.config, vals] using call_inv store [] [call] rfl hi

 theorem second_call_inv (ha : Adequate host F T G D₀ D₁) (p : Values) (s : Store Unit) (hp : F p s)
    {d : Config Unit} (h : Step .spec host (config (.secondCall p s)) d) : d = config (.secondHost p s) := by
  simpa [config] using call_inv s (coreValues p) [] (ha.hostLookup p s hp) h

 theorem next (ha : Adequate host F T G D₀ D₁) {p : Phase} {d : Config Unit}
    (hp : Admitted F T G p) (h : Step .spec host (config p) d) :
    ∃ q, d = config q ∧ Admitted F T G q ∧
      (stage q < stage p ∨ (stage q = stage p ∧ residue q < residue p) ∨ Divergent F D₀ D₁) := by
  cases p with
  | start => exact ⟨.invoke, start_inv h, trivial, .inl (by decide)⟩
  | invoke => exact ⟨.firstCall, invoke_inv h, trivial, .inl (by decide)⟩
  | firstCall => exact ⟨.firstHost, first_call_inv h, trivial, .inl (by decide)⟩
  | firstHost =>
    rcases (first_host_iff ha _).mp h with ⟨p, s, hs, he⟩ | ⟨t, ht, he⟩ | ⟨hd, he⟩
    · exact ⟨.secondCall p s, he, hs, .inl (by simp [stage])⟩
    · exact ⟨.earlyTrap t, he, ht, .inl (by simp [stage])⟩
    · exact ⟨.firstHost, he, trivial, .inr (.inr (.inl hd))⟩
  | secondCall p s => exact ⟨.secondHost p s, second_call_inv ha p s hp h, hp, .inl (by simp [stage])⟩
  | secondHost p s =>
    rcases (second_host_iff ha p s hp _).mp h with ⟨t, q, hq, he⟩ | ⟨t, ht, he⟩ | ⟨hd, he⟩
    · exact ⟨.label t (.values (p ++ q)), he, .inr ⟨p, s, .values q, hp, hq, rfl⟩, .inl (by simp [stage])⟩
    · exact ⟨.trap (coreValues p) t, he, .inr ⟨p, s, .trap, hp, ht, rfl⟩, .inl (by simp [stage])⟩
    · exact ⟨.secondHost p s, he, hp, .inr (.inr (.inr ⟨p, s, hp, hd⟩))⟩
  | earlyTrap t =>
    exact ⟨.label t .trap, SequentialStart.early_trap_inv h, .inl ⟨hp, rfl⟩, .inl (by simp [stage])⟩
  | trap w t =>
    rcases trap_inv w t h with ⟨u, hu, he⟩ | ⟨_, he⟩
    · exact ⟨.trap u t, he, hp, .inr (.inl ⟨rfl, by simpa [residue] using hu⟩)⟩
    · exact ⟨.frame t .trap, he, hp, .inl (by simp [stage])⟩
  | label t r => exact ⟨.frame t r, CallerPolicy.label_successor h, hp, .inl (by simp [stage])⟩
  | frame t r =>
    obtain ⟨hv, he⟩ := (CallerPolicy.frame_step_iff t r _).mp h
    exact ⟨.done t r, he, ⟨hp, hv⟩, .inl (by simp [stage])⟩
  | done t r => exact False.elim (Step.result_stuck r.toCore h)

 theorem reachable (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (h : Steps .spec host (config .start) c) : ∃ p, c = config p ∧ Admitted F T G p := by
  induction h with
  | refl => exact ⟨.start, rfl, trivial⟩
  | tail _ hs ih =>
    obtain ⟨p, rfl, hp⟩ := ih
    exact next ha hp hs |>.imp fun q hq => ⟨hq.1, hq.2.1⟩

 theorem no_divergence (ha : Adequate host F T G D₀ D₁) (hn : ¬ Divergent F D₀ D₁) :
    ¬ Diverges .spec host (config .start) := by
  have aux : ∀ k p, stage p = k → Admitted F T G p → ¬ Diverges .spec host (config p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have inner : ∀ n p, stage p = k → residue p = n → Admitted F T G p → ¬ Diverges .spec host (config p) := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n jh =>
          intro p hk hr hp hd
          obtain ⟨d, hs, hd⟩ := hd.unfold
          obtain ⟨q, he, hq, hl | ⟨hk', hl⟩ | hD⟩ := next ha hp hs
          · rw [he] at hd
            exact ih (stage q) (by omega) q rfl hq hd
          · rw [he] at hd
            exact jh (residue q) (by omega) q (by omega) rfl hq hd
          · exact hn hD
      exact fun p hp => inner (residue p) p hp rfl
  exact aux _ .start rfl trivial

 theorem first_prefix (host : HostSemantics Unit) : Steps .spec host (config .start) (config .firstHost) :=
  SequentialStart.first_prefix host

 theorem second_prefix (ha : Adequate host F T G D₀ D₁) (p : Values) (s : Store Unit) (hp : F p s) :
    Steps .spec host (config .start) (config (.secondHost p s)) := by
  have hb : Step .spec host ⟨s, frame, [call]⟩ ⟨s, frame, invoke⟩ :=
    .call (a := 0) (fi := HostTransport.hostFunction) rfl (ha.hostLookup p s hp)
  have hc : Step .spec host (config (.secondCall p s)) (config (.secondHost p s)) :=
    .ctxtFrame (.ctxtLabel (Sim.Step.vals_left hb (coreValues p)))
  exact (first_prefix host).trans ((Relation.ReflTransGen.single
    ((first_host_iff ha _).mpr (.inl ⟨p, s, hp, rfl⟩))).trans (Relation.ReflTransGen.single hc))

 theorem divergence_iff (ha : Adequate host F T G D₀ D₁) :
    Diverges .spec host (config .start) ↔ Divergent F D₀ D₁ := by
  constructor
  · intro h; by_contra hn; exact no_divergence ha hn h
  · rintro (hd | ⟨p, s, hp, hd⟩)
    · exact InfiniteTrace.of_steps (first_prefix host) ⟨fun _ => config .firstHost, rfl,
        fun _ => (first_host_iff ha _).mpr (.inr (.inr ⟨hd, rfl⟩))⟩
    · exact InfiniteTrace.of_steps (second_prefix ha p s hp) ⟨fun _ => config (.secondHost p s), rfl,
        fun _ => (second_host_iff ha p s hp _).mpr (.inr (.inr ⟨hd, rfl⟩))⟩

 theorem clear_trap (host : HostSemantics Unit) (p : Values) (t : Store Unit) :
    Steps .spec host (config (.trap (coreValues p) t)) (config (.label t .trap)) := by
  cases p with
  | nil => exact .refl
  | cons v vs =>
    have hb : Step .spec host ⟨t, frame, vals (coreValues (v :: vs)) ++ [.trap]⟩ ⟨t, frame, [.trap]⟩ := by
      simpa only [List.append_nil] using (Step.trapInstrs (P := .spec) (host := host) (s := t) (f := frame)
        (vs := coreValues (v :: vs)) (rest := []) (.inl (by simp [coreValues])))
    exact Relation.ReflTransGen.single (.ctxtFrame (.ctxtLabel hb))

 theorem raw_trace (ha : Adequate host F T G D₀ D₁) (t : Store Unit) (r : NativeResult)
    (hr : Returned F T G t r) : Steps .spec host (config .start) (config (.frame t r)) := by
  have hl : Steps .spec host (config .start) (config (.label t r)) := by
    rcases hr with ⟨ht, rfl⟩ | ⟨p, s, q, hp, hq, rfl⟩
    · exact (first_prefix host).trans ((Relation.ReflTransGen.single
        ((first_host_iff ha _).mpr (.inr (.inl ⟨t, ht, rfl⟩)))).trans
        (Relation.ReflTransGen.single (.ctxtFrame (.ctxtLabel (.trapInstrs (vs := []) (.inr (by decide)))))))
    · cases q with
      | values q => exact (second_prefix ha p s hp).trans (Relation.ReflTransGen.single
          ((second_host_iff ha p s hp _).mpr (.inl ⟨t, q, hq, rfl⟩)))
      | trap => exact (second_prefix ha p s hp).trans ((Relation.ReflTransGen.single
          ((second_host_iff ha p s hp _).mpr (.inr (.inl ⟨t, hq, rfl⟩)))).trans (clear_trap host p t))
  have hs : Step .spec host (config (.label t r)) (config (.frame t r)) := by
    cases r with
    | trap => exact .ctxtFrame .trapLabel
    | values vs => exact .ctxtFrame (.labelVals (vs := vs.map Silmaril.Wasm.Execution.Runtime.Value.toCore))
  exact hl.trans (Relation.ReflTransGen.single hs)

 theorem result_phase {p : Phase} {res : Result} (hc : (config p).code = res.toAdmin) :
    ∃ t r, p = .done t r ∧ res = r.toCore := by
  cases p with
  | done t r => exact ⟨t, r, rfl, (HostTransport.result_admin_inj hc).symm⟩
  | start | invoke | firstCall | firstHost | secondCall p s | secondHost p s | earlyTrap t | trap w t | label t r | frame t r =>
    have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
    cases res <;> simp [config, SequentialStart.config, wrap, SequentialStart.wrap, invoke, SequentialStart.invoke,
      call, SequentialStart.call, CallerPolicy.config, Result.toAdmin,
      Silmaril.Wasm.SingleThreaded.Det.fnv_vals, Silmaril.Wasm.SingleThreaded.Det.fnv, Admin.val?] at hf

 theorem finishes_iff (ha : Adequate host F T G D₀ D₁) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host (config .start) d res ↔ ∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧
      d = config (.done t r) ∧ res = r.toCore := by
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨p, rfl, hp⟩ := reachable ha hs
    obtain ⟨t, r, rfl, he⟩ := result_phase hc
    exact ⟨t, r, hp.1, hp.2, rfl, he⟩
  · rintro ⟨t, r, hr, hv, rfl, rfl⟩
    exact ⟨(raw_trace ha t r hr).trans
      (Relation.ReflTransGen.single ((CallerPolicy.frame_step_iff t r _).mpr ⟨hv, rfl⟩)), rfl⟩

 theorem instantiated_finishes_iff (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) (d : Config Unit) (res : Result) :
    Entry.Finishes .spec host c d res ↔ ∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧
      d = config (.done t r) ∧ res = r.toCore := by
  rw [SequentialStart.instantiate_inv hc]
  exact finishes_iff ha d res

 theorem behaviour_iff (ha : Adequate host F T G D₀ D₁) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (config .start) ↔
      (∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ Divergent F D₀ D₁) := by
  constructor
  · rintro (⟨d, res, hs, hc, hb⟩ | ⟨hb, hd⟩)
    · obtain ⟨t, r, hr, hv, _, rfl⟩ := (finishes_iff ha d res).mp ⟨hs, hc⟩
      exact .inl ⟨t, r, hr, hv, hb⟩
    · exact .inr ⟨hb, (divergence_iff ha).mp hd⟩
  · rintro (⟨t, r, hr, hv, rfl⟩ | ⟨rfl, hd⟩)
    · have hf := (finishes_iff ha _ _).mpr ⟨t, r, hr, hv, rfl, rfl⟩
      exact mem_behavioursOf hf.1 hf.2
    · exact .inr ⟨rfl, (divergence_iff ha).mpr hd⟩

 theorem native_from_returned {src : V1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (t : Store Unit) (r : NativeResult) (hr : Returned F T G t r) (hv : CallerStart.VoidResult r) :
    ∃ n, V1.Execution.Instantiation src HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r ∧
      CallerPolicy.StoreRel n t := by
  rcases hr with ⟨ht, rfl⟩ | ⟨p, s, q, hp, hq, rfl⟩
  · obtain ⟨n, hn, ht⟩ := hs.trap t ht
    exact ⟨n, SequentialStart.native_early_trap src n hn, ht⟩
  · obtain ⟨n, m, hn, hf, hm, _, ht⟩ := hs.success p s t q hp hq
    exact ⟨m, native_two src p n m q hn hf hm hv, ht⟩

 theorem native_from_divergent {src : V1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (hd : Divergent F D₀ D₁) : V1.Execution.InstantiationDiverges src HostTransport.nativeStore sourceModule [.func ⟨0⟩] := by
  rcases hd with hd | ⟨p, s, hp, hd⟩
  · exact SequentialStart.native_first_divergence src (hs.firstDiv hd)
  · obtain ⟨n, hn, hf, hh, _⟩ := hs.secondDiv p s hp hd
    exact native_second_divergence src p n hn hf hh

 theorem native_result_iff (ha : Adequate host F T G D₀ D₁) {src : V1.Execution.HostSemantics Unit}
    {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) (res : Result) :
    (∃ d, Entry.Finishes .spec host (config .start) d res) ↔
      ∃ n r, V1.Execution.Instantiation src HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r ∧
        res = r.toCore := by
  constructor
  · rintro ⟨d, hf⟩
    obtain ⟨t, r, hr, hv, _, he⟩ := (finishes_iff ha d res).mp hf
    obtain ⟨n, hn, _⟩ := native_from_returned hs t r hr hv
    exact ⟨n, r, hn, he⟩
  · rintro ⟨n, r, hn, rfl⟩
    obtain ⟨c, d, hi, hp, ho, _, _⟩ := (hn.toLime hl).toCore hc SequentialStart.bounds
    rw [SequentialStart.instantiate_inv hi] at hp
    exact ⟨d, hp, ho⟩

 theorem native_divergence_iff (ha : Adequate host F T G D₀ D₁) {src : V1.Execution.HostSemantics Unit}
    {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (hl : Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    Diverges .spec host (config .start) ↔
      V1.Execution.InstantiationDiverges src HostTransport.nativeStore sourceModule [.func ⟨0⟩] := by
  constructor
  · intro hd; exact native_from_divergent hs ((divergence_iff ha).mp hd)
  · intro hd
    obtain ⟨c, hi, hh⟩ := (V1.Execution.instantiationDiverges_toLime hl hd).toCore hc SequentialStart.bounds
    rw [SequentialStart.instantiate_inv hi] at hh
    exact hh

 theorem projected_finish (ha : Adequate host F T G D₀ D₁) {src : V1.Execution.HostSemantics Unit}
    (hs : ReplySound src F T G D₀ D₁) {c d : Config Unit} {res : Result}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c)
    (hf : Entry.Finishes .spec host c d res) :
    ∃ n r, V1.Execution.Instantiation src HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r ∧
      CallerPolicy.StoreRel n d.store ∧ d.frame = frame ∧ res = r.toCore := by
  obtain ⟨t, r, hr, hv, rfl, he⟩ := (instantiated_finishes_iff ha hc d res).mp hf
  obtain ⟨n, hn, ht⟩ := native_from_returned hs t r hr hv
  exact ⟨n, r, hn, ht, rfl, he⟩

 theorem native_second_correspondence {src : V1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (p : Values) (s : Store Unit) (hp : F p s) : ∃ n,
    V1.Execution.Steps src (NoStart.initial prepared)
      (nativeWrap n (V1.Execution.values p ++ [.invoke ⟨0⟩])) ∧
    n.funcs[0]? = some (.host ⟨[], []⟩ ()) ∧ CallerPolicy.StoreRel n s := by
  obtain ⟨n, hn, hf, ht⟩ := hs.firstSuccess p s hp
  exact ⟨n, native_second_reached src p n hn, hf, ht⟩

 theorem trap_no_divergence (host : HostSemantics Unit) (w : List Val) (t : Store Unit) :
    ¬ Diverges .spec host (config (.trap w t)) := by
  have aux : ∀ n w, w.length = n → ¬ Diverges .spec host (config (.trap w t)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hw hd
      obtain ⟨d, hs, hd⟩ := hd.unfold
      rcases trap_inv w t hs with ⟨u, hu, he⟩ | ⟨_, he⟩
      · rw [he] at hd
        exact ih u.length (by omega) u rfl hd
      · rw [he] at hd
        exact CallerPolicy.post_reply_no_divergence t .trap (.inr (.inl rfl)) hd
  exact aux _ w rfl

 theorem all_replies_supported_iff :
    (∀ t r, Returned F T G t r → CallerStart.VoidResult r) ↔
      (∀ p s t q, F p s → G s q t → q = .trap ∨ (p = [] ∧ q = .values [])) := by
  constructor
  · intro h p s t q hp hq
    exact (void_append p q).mp (h t (appendResult p q) (.inr ⟨p, s, q, hp, hq, rfl⟩))
  · intro h t r hr
    rcases hr with ⟨_, rfl⟩ | ⟨p, s, q, hp, hq, rfl⟩
    · trivial
    · exact (void_append p q).mpr (h p s t q hp hq)

 theorem values_frame_step_iff (p q : Values) (t : Store Unit) (d : Config Unit) :
    Step .spec host (config (.frame t (.values (p ++ q)))) d ↔
      p = [] ∧ q = [] ∧ d = config (.done t (.values (p ++ q))) := by
  simpa [config, CallerStart.VoidResult, and_assoc] using CallerPolicy.frame_step_iff (host := host) t (.values (p ++ q)) d

 theorem empty_second_trace (ha : Adequate host F T G D₀ D₁) (p : Values) (s t : Store Unit)
    (hp : F p s) (hq : G s (.values []) t) :
    Steps .spec host (config .start) (config (.frame t (.values p))) := by
  simpa only [List.append_nil] using raw_trace ha t (.values (p ++ [])) (.inr ⟨p, s, .values [], hp, hq, rfl⟩)

 theorem second_blocked_iff (ha : Adequate host F T G D₀ D₁) (p : Values) (s : Store Unit) (hp : F p s) :
    (∀ d, ¬ Step .spec host (config (.secondHost p s)) d) ↔ (∀ t r, ¬ G s r t) ∧ ¬ D₁ s := by
  constructor
  · intro ht
    constructor
    · intro t r hr
      cases r with
      | trap => exact ht _ ((second_host_iff ha p s hp _).mpr (.inr (.inl ⟨t, hr, rfl⟩)))
      | values q => exact ht _ ((second_host_iff ha p s hp _).mpr (.inl ⟨t, q, hr, rfl⟩))
    · exact fun hd => ht _ ((second_host_iff ha p s hp _).mpr (.inr (.inr ⟨hd, rfl⟩)))
  · rintro ⟨hr, hd⟩ d hh
    rcases (second_host_iff ha p s hp _).mp hh with ⟨t, q, h, _⟩ | ⟨t, h, _⟩ | ⟨h, _⟩
    · exact hr t (.values q) h
    · exact hr t .trap h
    · exact hd h

 theorem instantiated_behaviours (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) :
    behavioursOf .spec host c = {b |
      (∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ Divergent F D₀ D₁)} := by
  rw [SequentialStart.instantiate_inv hc]
  ext b
  exact behaviour_iff ha b

 theorem instantiated_divergence_iff (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) :
    Diverges .spec host c ↔ Divergent F D₀ D₁ := by
  rw [SequentialStart.instantiate_inv hc]
  exact divergence_iff ha

 theorem projected_finishes_iff (ha : Adequate host F T G D₀ D₁) {X : Type} (project : Store Unit → X)
    {c : Config Unit} (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) (x : X) (res : Result) :
    (∃ d, Entry.Finishes .spec host c d res ∧ project d.store = x) ↔
      ∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧ project t = x ∧ res = r.toCore := by
  constructor
  · rintro ⟨d, hf, hp⟩
    obtain ⟨t, r, hr, hv, rfl, he⟩ := (instantiated_finishes_iff ha hc d res).mp hf
    exact ⟨t, r, hr, hv, hp, he⟩
  · rintro ⟨t, r, hr, hv, hp, he⟩
    exact ⟨_, (instantiated_finishes_iff ha hc _ res).mpr ⟨t, r, hr, hv, rfl, he⟩, hp⟩

 theorem first_blocked_iff (ha : Adequate host F T G D₀ D₁) :
    (∀ d, ¬ Step .spec host (config .firstHost) d) ↔ (∀ p s, ¬ F p s) ∧ (∀ t, ¬ T t) ∧ ¬ D₀ := by
  constructor
  · intro ht
    exact ⟨fun p s hp => ht _ ((first_host_iff ha _).mpr (.inl ⟨p, s, hp, rfl⟩)),
      fun t hh => ht _ ((first_host_iff ha _).mpr (.inr (.inl ⟨t, hh, rfl⟩))),
      fun hd => ht _ ((first_host_iff ha _).mpr (.inr (.inr ⟨hd, rfl⟩)))⟩
  · rintro ⟨hf, ht, hd⟩ d hs
    rcases (first_host_iff ha d).mp hs with ⟨p, s, hh, _⟩ | ⟨t, hh, _⟩ | ⟨hh, _⟩
    · exact hf p s hh
    · exact ht t hh
    · exact hd hh
end Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs

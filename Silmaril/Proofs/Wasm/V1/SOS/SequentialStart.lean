module
public import Silmaril.Proofs.Wasm.V1.SOS.SequentialStartNative
public import Silmaril.Proofs.Wasm.V1.SOS.SequentialStartExit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialStart.Proofs
open Silmaril.Wasm.Execution.Core
variable {host : HostSemantics Unit} {F T : Store Unit → Prop}
  {G : Store Unit → NativeResult → Store Unit → Prop} {D₀ : Prop} {D₁ : Store Unit → Prop}

 theorem allocation : allocModule? HostTransport.coreStore source [.func 0] [] [] [] = some (store, frame.module) := rfl

 theorem instantiate_inv {c : Config Unit}
    (h : Instantiate .spec host HostTransport.coreStore source [.func 0] c) : c = config .start := by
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

 theorem exists_entry (host : HostSemantics Unit) : Instantiate .spec host HostTransport.coreStore source [.func 0] (config .start) := by
  have hp := V1.Execution.prepare?_toLime HostTransport.nativeStore sourceModule [.func ⟨0⟩] prepare_exact
  obtain ⟨c, s, hc, _⟩ := Silmaril.Wasm.Lime1.Execution.prepare_core
    (tgt := host) bounds valid.toLime imports.toLime hp
  exact instantiate_inv hc ▸ hc

 theorem start_step (host : HostSemantics Unit) : Step .spec host (config .start) (config .invoke) :=
  .call (a := 1) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) function.toLime)) rfl rfl

 theorem start_inv {d : Config Unit} (h : Step .spec host (config .start) d) : d = config .invoke :=
  h.call_inv_of (a := 1) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) function.toLime)) rfl rfl

 theorem invoke_step (host : HostSemantics Unit) : Step .spec host (config .invoke) (config .firstCall) :=
  .callRefFunc (vs := []) (ps := .nil) (rs := .nil)
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) function.toLime))
    (code := function.toLime.toCore) (by trivial) rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl

 theorem invoke_inv {d : Config Unit} (h : Step .spec host (config .invoke) d) : d = config .firstCall :=
  h.callRef_wasm_inv_exact (vs := []) (a := 1)
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) function.toLime))
    (code := function.toLime.toCore) (by trivial) rfl rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl

 theorem busy_inv (s : Store Unit) (b : Bool) (tail : List Admin) {d : Config Unit}
    (h : Step .spec host (wrap s (busy b tail)) d) :
    ∃ s' f' code, Step .spec host ⟨s, frame, busy b tail⟩ ⟨s', f', code⟩ ∧
      d = ⟨s', frame, [.frame 0 f' [.label 0 [] code]]⟩ := by
  obtain ⟨s', f', code, hs, hd⟩ := Termination.frame_label_inv h
  rcases hs.label_inv with ⟨_, _, _, hi, he⟩ | ⟨out, hx, _⟩
  · cases he; exact ⟨_, _, _, hi, hd⟩
  · exact False.elim (no_busy_exit b tail hx)

 theorem first_call_step (host : HostSemantics Unit) : Step .spec host (config .firstCall) (config .firstHost) :=
  .ctxtFrame (.ctxtLabel (.ctxtInstrs (vs := []) (rest := [call])
    (.call (a := 0) (fi := HostTransport.hostFunction) rfl rfl) (.inr (by decide))))

 theorem first_call_inv {d : Config Unit} (h : Step .spec host (config .firstCall) d) : d = config .firstHost := by
  obtain ⟨s, f, code, hi, hd⟩ := busy_inv store false [call] h
  obtain ⟨a, fi, hm, hf, he⟩ := hi.call_vals_inv_seq (vs := [])
  have ha : a = 0 := by
    change some 0 = some a at hm
    exact (Option.some.inj hm).symm
  subst a
  have hfi : fi = HostTransport.hostFunction := by
    change some HostTransport.hostFunction = some fi at hf
    exact (Option.some.inj hf).symm
  subst fi
  cases he
  exact hd

 theorem first_host_iff (ha : Adequate host F T G D₀ D₁) (d : Config Unit) :
    Step .spec host (config .firstHost) d ↔
      (∃ s, F s ∧ d = config (.secondCall s)) ∨
      (∃ t, T t ∧ d = config (.earlyTrap t)) ∨ (D₀ ∧ d = config .firstHost) := by
  constructor
  · intro h
    obtain ⟨s, f, code, hi, hd⟩ := busy_inv store true [call] h
    obtain ⟨vs₁, vs₂, ps, rs, hv, _, _, ho⟩ := hi.callRef_host_inv_seq (vs := []) (a := 0)
      (fi := HostTransport.hostFunction) (hh := ()) (by trivial) rfl rfl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv.symm
    rcases ho with ⟨t, r, hh, he⟩ | ⟨hh, he⟩
    · rcases (ha.first t r).mp hh with ⟨hs, rfl⟩ | ⟨ht, rfl⟩
      · cases he; exact .inl ⟨_, hs, hd⟩
      · cases he; exact .inr (.inl ⟨_, ht, hd⟩)
    · cases he; exact .inr (.inr ⟨ha.firstDiv.mp hh, hd⟩)
  · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨hd, rfl⟩)
    · exact .ctxtFrame (.ctxtLabel (.ctxtInstrs (vs := []) (rest := [call])
        (.callRefHost (r := .values []) (vs := []) (ps := .nil) (rs := .nil) (fi := HostTransport.hostFunction)
          (by trivial) rfl (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
          ((ha.first _ _).mpr (.inl ⟨hs, rfl⟩))) (.inr (by decide))))
    · exact .ctxtFrame (.ctxtLabel (.ctxtInstrs (vs := []) (rest := [call])
        (.callRefHost (r := .trap) (vs := []) (ps := .nil) (rs := .nil) (fi := HostTransport.hostFunction)
          (by trivial) rfl (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
          ((ha.first _ _).mpr (.inr ⟨ht, rfl⟩))) (.inr (by decide))))
    · exact .ctxtFrame (.ctxtLabel (.ctxtInstrs (vs := []) (rest := [call])
        (.callRefHostDiv (vs := []) (ps := .nil) (rs := .nil) (fi := HostTransport.hostFunction)
          (by trivial) rfl (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
          (ha.firstDiv.mpr hd)) (.inr (by decide))))

 theorem second_call_inv (ha : Adequate host F T G D₀ D₁) (s : Store Unit) (hs : F s) {d : Config Unit}
    (h : Step .spec host (config (.secondCall s)) d) : d = config (.secondHost s) := by
  obtain ⟨t, f, code, hi, hd⟩ := busy_inv s false [] h
  have he := hi.call_inv_of (a := 0) (fi := HostTransport.hostFunction) rfl (ha.hostLookup s hs)
  cases he
  exact hd

 theorem second_host_iff (ha : Adequate host F T G D₀ D₁) (s : Store Unit) (hs : F s) (d : Config Unit) :
    Step .spec host (config (.secondHost s)) d ↔
      (∃ t r, G s r t ∧ d = config (.label t r)) ∨ (D₁ s ∧ d = config (.secondHost s)) := by
  constructor
  · intro h
    obtain ⟨t, f, code, hi, hd⟩ := busy_inv s true [] h
    obtain ⟨vs₁, vs₂, ps, rs, hv, _, _, ho⟩ := hi.callRef_host_inv (vs := []) (a := 0)
      (fi := HostTransport.hostFunction) (hh := ()) (by trivial) (ha.hostLookup s hs) rfl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv.symm
    rcases ho with ⟨t, r, hh, he⟩ | ⟨hh, he⟩
    · obtain ⟨q, hq, rfl⟩ := (ha.second s hs t r).mp hh
      cases he; exact .inl ⟨_, q, hq, hd⟩
    · cases he; exact .inr ⟨(ha.secondDiv s hs).mp hh, hd⟩
  · rintro (⟨t, r, hr, rfl⟩ | ⟨hd, rfl⟩)
    · exact .ctxtFrame (.ctxtLabel (.callRefHost (r := r.toCore) (vs := []) (ps := .nil) (rs := .nil)
        (fi := HostTransport.hostFunction) (by trivial) (ha.hostLookup s hs)
        (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
        ((ha.second s hs _ _).mpr ⟨r, hr, rfl⟩)))
    · exact .ctxtFrame (.ctxtLabel (.callRefHostDiv (vs := []) (ps := .nil) (rs := .nil)
        (fi := HostTransport.hostFunction) (by trivial) (ha.hostLookup s hs)
        (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
        ((ha.secondDiv s hs).mpr hd)))

 theorem early_trap_inv {t : Store Unit} {d : Config Unit}
    (h : Step .spec host (config (.earlyTrap t)) d) : d = config (.label t .trap) := by
  obtain ⟨s, f, code, hs, hd⟩ := Termination.frame_label_inv h
  rcases hs.label_inv with ⟨_, _, _, hi, he⟩ | ⟨out, hx, _⟩
  · have hh := trap_tail_inv hi
    cases hh
    cases he
    exact hd
  · exact False.elim (no_trap_tail_exit hx)

 theorem next (ha : Adequate host F T G D₀ D₁) {p : Phase} {d : Config Unit}
    (hp : Admitted F T G p) (h : Step .spec host (config p) d) :
    ∃ q, d = config q ∧ Admitted F T G q ∧ (rank q < rank p ∨ Divergent F D₀ D₁) := by
  cases p with
  | start => exact ⟨.invoke, start_inv h, trivial, .inl (by decide)⟩
  | invoke => exact ⟨.firstCall, invoke_inv h, trivial, .inl (by decide)⟩
  | firstCall => exact ⟨.firstHost, first_call_inv h, trivial, .inl (by decide)⟩
  | firstHost =>
    rcases (first_host_iff ha _).mp h with ⟨s, hs, he⟩ | ⟨t, ht, he⟩ | ⟨hd, he⟩
    · exact ⟨.secondCall s, he, hs, .inl (by simp [rank])⟩
    · exact ⟨.earlyTrap t, he, ht, .inl (by simp [rank])⟩
    · exact ⟨.firstHost, he, trivial, .inr (.inl hd)⟩
  | secondCall s => exact ⟨.secondHost s, second_call_inv ha s hp h, hp, .inl (by simp [rank])⟩
  | secondHost s =>
    rcases (second_host_iff ha s hp _).mp h with ⟨t, r, hr, he⟩ | ⟨hd, he⟩
    · exact ⟨.label t r, he, .inr ⟨s, hp, hr⟩, .inl (by simp [rank])⟩
    · exact ⟨.secondHost s, he, hp, .inr (.inr ⟨s, hp, hd⟩)⟩
  | earlyTrap t => exact ⟨.label t .trap, early_trap_inv h, .inl ⟨hp, rfl⟩, .inl (by simp [rank])⟩
  | label t r => exact ⟨.frame t r, CallerPolicy.label_successor h, hp, .inl (by simp [rank])⟩
  | frame t r =>
    obtain ⟨hv, he⟩ := (CallerPolicy.frame_step_iff t r _).mp h
    exact ⟨.done t r, he, ⟨hp, hv⟩, .inl (by simp [rank])⟩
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
  have aux : ∀ k p, rank p = k → Admitted F T G p → ¬ Diverges .spec host (config p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp ha' hd
      obtain ⟨d, hs, hd⟩ := hd.unfold
      obtain ⟨q, he, hq, hr | hD⟩ := next ha ha' hs
      · rw [he] at hd
        exact ih (rank q) (by omega) q rfl hq hd
      · exact hn hD
  exact aux _ .start rfl trivial

 theorem first_prefix (host : HostSemantics Unit) : Steps .spec host (config .start) (config .firstHost) :=
  (Relation.ReflTransGen.single (start_step host)).trans
    ((Relation.ReflTransGen.single (invoke_step host)).trans (Relation.ReflTransGen.single (first_call_step host)))

 theorem second_prefix (ha : Adequate host F T G D₀ D₁) (s : Store Unit) (hs : F s) :
    Steps .spec host (config .start) (config (.secondHost s)) := by
  have hc : Step .spec host (config (.secondCall s)) (config (.secondHost s)) :=
    .ctxtFrame (.ctxtLabel (.call (a := 0) (fi := HostTransport.hostFunction) rfl (ha.hostLookup s hs)))
  exact (first_prefix host).trans ((Relation.ReflTransGen.single
    ((first_host_iff ha _).mpr (.inl ⟨s, hs, rfl⟩))).trans (Relation.ReflTransGen.single hc))

 theorem divergence_iff (ha : Adequate host F T G D₀ D₁) :
    Diverges .spec host (config .start) ↔ Divergent F D₀ D₁ := by
  constructor
  · intro h; by_contra hn; exact no_divergence ha hn h
  · rintro (hd | ⟨s, hs, hd⟩)
    · exact InfiniteTrace.of_steps (first_prefix host) ⟨fun _ => config .firstHost, rfl,
        fun _ => (first_host_iff ha _).mpr (.inr (.inr ⟨hd, rfl⟩))⟩
    · exact InfiniteTrace.of_steps (second_prefix ha s hs) ⟨fun _ => config (.secondHost s), rfl,
        fun _ => (second_host_iff ha s hs _).mpr (.inr ⟨hd, rfl⟩)⟩

 theorem raw_trace (ha : Adequate host F T G D₀ D₁) (t : Store Unit) (r : NativeResult)
    (hr : Returned F T G t r) : Steps .spec host (config .start) (config (.frame t r)) := by
  have hl : Steps .spec host (config .start) (config (.label t r)) := by
    rcases hr with ⟨ht, rfl⟩ | ⟨s, hs, hg⟩
    · exact (first_prefix host).trans ((Relation.ReflTransGen.single
        ((first_host_iff ha _).mpr (.inr (.inl ⟨t, ht, rfl⟩)))).trans
        (Relation.ReflTransGen.single (.ctxtFrame (.ctxtLabel (.trapInstrs (vs := []) (.inr (by decide)))))))
    · exact (second_prefix ha s hs).trans (Relation.ReflTransGen.single
        ((second_host_iff ha s hs _).mpr (.inl ⟨t, r, hg, rfl⟩)))
  have hs : Step .spec host (config (.label t r)) (config (.frame t r)) := by
    cases r with
    | trap => exact .ctxtFrame .trapLabel
    | values vs => exact .ctxtFrame (.labelVals (vs := vs.map Silmaril.Wasm.Execution.Runtime.Value.toCore))
  exact hl.trans (Relation.ReflTransGen.single hs)

 theorem result_phase {p : Phase} {res : Result} (hc : (config p).code = res.toAdmin) :
    ∃ t r, p = .done t r ∧ res = r.toCore := by
  cases p with
  | done t r => exact ⟨t, r, rfl, (HostTransport.result_admin_inj hc).symm⟩
  | start | invoke | firstCall | firstHost | secondCall s | secondHost s | earlyTrap t | label t r | frame t r =>
    have hf := congrArg Silmaril.Wasm.SingleThreaded.Det.fnv hc
    cases res <;> simp [config, wrap, invoke, call, CallerPolicy.config, Result.toAdmin,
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
  rw [instantiate_inv hc]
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

 theorem instantiated_behaviours (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) :
    behavioursOf .spec host c = {b |
      (∃ t r, Returned F T G t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ Divergent F D₀ D₁)} := by
  rw [instantiate_inv hc]
  ext b
  exact behaviour_iff ha b

 theorem native_from_returned {src : V1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (t : Store Unit) (r : NativeResult) (hr : Returned F T G t r) (hv : CallerStart.VoidResult r) :
    ∃ n, V1.Execution.Instantiation src HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r ∧
      CallerPolicy.StoreRel n t := by
  rcases hr with ⟨ht, rfl⟩ | ⟨s, hf, hg⟩
  · obtain ⟨n, hn, hp⟩ := hs.trap t ht
    exact ⟨n, native_early_trap src n hn, hp⟩
  · obtain ⟨n, m, hn, hlookup, hm, _, hp⟩ := hs.success s t r hf hg
    exact ⟨m, native_two src n m r hn hlookup hm hv, hp⟩

 theorem native_from_divergent {src : V1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (hd : Divergent F D₀ D₁) : V1.Execution.InstantiationDiverges src HostTransport.nativeStore sourceModule [.func ⟨0⟩] := by
  rcases hd with hd | ⟨s, hf, hd⟩
  · exact native_first_divergence src (hs.firstDiv hd)
  · obtain ⟨n, hn, hf, hh, _⟩ := hs.secondDiv s hf hd
    exact native_second_divergence src n hn hf hh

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
    obtain ⟨c, d, hi, hp, ho, _, _⟩ := (hn.toLime hl).toCore hc bounds
    rw [instantiate_inv hi] at hp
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
    obtain ⟨c, hi, hh⟩ := (V1.Execution.instantiationDiverges_toLime hl hd).toCore hc bounds
    exact instantiate_inv hi ▸ hh

 theorem projected_finish (ha : Adequate host F T G D₀ D₁) {src : V1.Execution.HostSemantics Unit}
    (hs : ReplySound src F T G D₀ D₁) {c d : Config Unit} {res : Result}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c)
    (hf : Entry.Finishes .spec host c d res) :
    ∃ n r, V1.Execution.Instantiation src HostTransport.nativeStore sourceModule [.func ⟨0⟩] n prepared.module r ∧
      CallerPolicy.StoreRel n d.store ∧ d.frame = frame ∧ res = r.toCore := by
  obtain ⟨t, r, hr, hv, rfl, he⟩ := (instantiated_finishes_iff ha hc d res).mp hf
  obtain ⟨n, hn, hp⟩ := native_from_returned hs t r hr hv
  exact ⟨n, r, hn, hp, rfl, he⟩

 theorem first_blocked_iff (ha : Adequate host F T G D₀ D₁) :
    (∀ d, ¬ Step .spec host (config .firstHost) d) ↔ (∀ s, ¬ F s) ∧ (∀ t, ¬ T t) ∧ ¬ D₀ := by
  constructor
  · intro ht
    exact ⟨fun s hs => ht _ ((first_host_iff ha _).mpr (.inl ⟨s, hs, rfl⟩)),
      fun t hh => ht _ ((first_host_iff ha _).mpr (.inr (.inl ⟨t, hh, rfl⟩))),
      fun hd => ht _ ((first_host_iff ha _).mpr (.inr (.inr ⟨hd, rfl⟩)))⟩
  · rintro ⟨hf, ht, hd⟩ d hs
    rcases (first_host_iff ha d).mp hs with ⟨s, hh, _⟩ | ⟨t, hh, _⟩ | ⟨hh, _⟩
    · exact hf s hh
    · exact ht t hh
    · exact hd hh

 theorem second_blocked_iff (ha : Adequate host F T G D₀ D₁) (s : Store Unit) (hs : F s) :
    (∀ d, ¬ Step .spec host (config (.secondHost s)) d) ↔ (∀ t r, ¬ G s r t) ∧ ¬ D₁ s := by
  constructor
  · intro ht
    exact ⟨fun t r hr => ht _ ((second_host_iff ha s hs _).mpr (.inl ⟨t, r, hr, rfl⟩)),
      fun hd => ht _ ((second_host_iff ha s hs _).mpr (.inr ⟨hd, rfl⟩))⟩
  · rintro ⟨hr, hd⟩ d hh
    rcases (second_host_iff ha s hs _).mp hh with ⟨t, r, h, _⟩ | ⟨h, _⟩
    · exact hr t r h
    · exact hd h

 theorem instantiated_divergence_iff (ha : Adequate host F T G D₀ D₁) {c : Config Unit}
    (hc : Instantiate .spec host HostTransport.coreStore source [.func 0] c) :
    Diverges .spec host c ↔ Divergent F D₀ D₁ := by
  rw [instantiate_inv hc]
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

 theorem native_second_correspondence {src : V1.Execution.HostSemantics Unit} (hs : ReplySound src F T G D₀ D₁)
    (s : Store Unit) (hf : F s) : ∃ n,
    V1.Execution.Steps src (NoStart.initial prepared) (nativeWrap n [.invoke ⟨0⟩]) ∧
    n.funcs[0]? = some (.host ⟨[], []⟩ ()) ∧ CallerPolicy.StoreRel n s := by
  obtain ⟨n, hn, hl, hp⟩ := hs.firstSuccess s hf
  exact ⟨n, native_second_reached src n hn, hl, hp⟩
end Silmaril.Wasm.V1.SOS.SequentialStart.Proofs

module

public import Silmaril.Wasm.V1.SOS.CallerStart.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerStart.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.Validation
open NopFamily (StepsN)

 theorem valid : ModuleValid sourceModule where
  types := by simp [sourceModule, HostStart.sourceModule, FuncTypeValid]
  imports := HostStart.valid.imports
  functions := by
    intro f hf
    simp only [sourceModule, List.mem_singleton] at hf
    subst f
    refine ⟨⟨[], []⟩, rfl, by simp [FuncTypeValid], ?_⟩
    exact .singleton (.call (ft := ⟨[], []⟩) _ rfl)
  tables := by simp [sourceModule, HostStart.sourceModule]
  memories := by simp [sourceModule, HostStart.sourceModule]
  globals := by simp [sourceModule, HostStart.sourceModule]
  elements := by simp [sourceModule, HostStart.sourceModule]
  data := by simp [sourceModule, HostStart.sourceModule]
  start := by simp [sourceModule, HostStart.sourceModule, StartValid, moduleContext, function, Idx.toNat]
  exports := by simp [sourceModule, HostStart.sourceModule]
  uniqueExports := by simp [sourceModule, HostStart.sourceModule]
  singleTable := by simp [sourceModule, HostStart.sourceModule, moduleContext]
  singleMemory := by simp [sourceModule, HostStart.sourceModule, moduleContext]

 theorem imports_iff {H : Type} (s : Store H) (a : FuncAddr) :
    ImportsMatch s sourceModule [.func a] ↔
      ∃ fn, s.funcs[a.value]? = some fn ∧ fn.type = ⟨[], []⟩ := HostStart.imports_iff s a

 theorem prepare_exact {H : Type} (s : Store H) (a : FuncAddr) :
    prepare? s sourceModule [.func a] = some (prepared s a) := by
  simp [prepare?, allocate?, sourceModule, HostStart.sourceModule, function,
    importedInstance, addresses, prepared, instanceFor, Idx.toNat]

 theorem imported_lookup {H : Type} (s : Store H) (a : FuncAddr) (fn : H)
    (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    (prepared s a).store.funcs[a.value]? = some (.host ⟨[], []⟩ fn) := by
  have ha : a.value < s.funcs.length := (List.getElem?_eq_some_iff.mp hf).1
  simpa [prepared, List.getElem?_append, ha] using hf

 theorem defined_lookup {H : Type} (s : Store H) (a : FuncAddr) :
    (prepared s a).store.funcs[s.funcs.length]? =
      some (.wasm ⟨[], []⟩ (instanceFor s a) function) := by simp [prepared]

 theorem invoke_step {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr) :
    Step host (config s a .invoke) (config s a .call) := by
  simpa [config, wrap, outer, NoStart.initial, prepared, function, values, expression] using
    (Step.invokeWasm (host := host) (prepared s a).store (outer s a) ⟨s.funcs.length⟩
      ⟨[], []⟩ (instanceFor s a) function [] (defined_lookup s a) rfl (by decide))

 theorem call_step {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr) :
    Step host (config s a .call) (config s a .host) :=
  .frame (.label (.call _ _ ⟨0⟩ a rfl) 0 []) 0 (outer s a)

 theorem parked_step_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (d : Config H) :
    Step host (config s a .host) d ↔
      (∃ t r, host fn (prepared s a).store [] (.returned t r) ∧ d = config s a (.labelResult t r)) ∨
      (host fn (prepared s a).store [] .diverged ∧ d = config s a .host) := by
  let c : Runtime.Callout H Instr := ⟨.frame 0 (outer s a) (.label 0 [] .hole), a, ⟨[], []⟩, fn, []⟩
  have hc : CalloutAt (config s a .host) c := ⟨rfl, imported_lookup s a fn hf, rfl⟩
  rw [hc.step_iff, Answer.iff]
  rfl

 theorem label_step {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (t : Store H) (r : Result) :
    Step host (config s a (.labelResult t r)) (config s a (.frameResult t r)) := by
  cases r with
  | trap => exact .frame (.pure _ _ (.labelTrap 0 [])) 0 (outer s a)
  | values vs => exact .frame (.pure _ _ (.labelDone 0 [] vs)) 0 (outer s a)

 theorem frame_step {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (t : Store H) (r : Result) (hr : VoidResult r) :
    Step host (config s a (.frameResult t r)) (config s a (.done t r)) := by
  cases r with
  | trap => exact .pure _ _ (.frameTrap 0 (outer s a))
  | values vs => cases hr; exact .pure _ _ (.frameDone 0 (outer s a) [] rfl)

 theorem trace {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (r : Result) (hh : host fn (prepared s a).store [] (.returned t r)) (hr : VoidResult r) :
    StepsN host 5 (config s a .invoke) (config s a (.done t r)) :=
  .cons (invoke_step host s a) (.cons (call_step host s a)
    (.cons ((parked_step_iff host s a fn hf _).mpr (.inl ⟨t, r, hh, rfl⟩))
      (.cons (label_step host s a t r) (.cons (frame_step host s a t r hr) (.refl _)))))

 theorem context_singleton {H : Type} {host : HostSemantics H}
    {s s' : Store H} {f f' : Frame} {before after : List Admin}
    (h : Step host ⟨s, f, before⟩ ⟨s', f', after⟩)
    {vs : List Value} {tail : List Admin} {x : Admin}
    (he : values vs ++ before ++ tail = [x]) : vs = [] ∧ before = [x] ∧ tail = [] := by
  rcases List.append_eq_singleton_iff.mp he with ⟨hb, _⟩ | ⟨hb, ht⟩
  · obtain ⟨_, hb⟩ := List.append_eq_nil_iff.mp hb
    have hn := h.firstRedex_ne_none
    simp_all
  · rcases List.append_eq_singleton_iff.mp hb with ⟨hv, hb⟩ | ⟨_, hb⟩
    · have hv' : vs = [] := by simpa [values] using hv
      exact ⟨hv', hb, ht⟩
    · have hn := h.firstRedex_ne_none
      simp_all

 theorem singleton_call {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) (hc : c.code = [.source (.call ⟨0⟩)]) {a : FuncAddr}
    (hf : c.frame.module.funcs[0]? = some a) : d = ⟨c.store, c.frame, [.invoke a]⟩ := by
  induction h with
  | pure s f hp => cases hp <;> simp_all [values, value]
  | context h vs tail ih =>
    obtain ⟨rfl, hb, rfl⟩ := context_singleton h hc
    simpa [values] using ih hb hf
  | call s f i b found =>
    simp only [List.singleton_inj, AdminInstr.source.injEq, Instr.call.injEq] at hc
    cases hc
    change f.module.funcs[0]? = some a at hf
    change f.module.funcs[0]? = some b at found
    rw [hf] at found
    cases found
    rfl
  | _ =>
    have hr := congrArg firstRedex hc
    simp only [firstRedex_append, firstRedex_values, Option.none_or, firstRedex_value_cons] at hr
    simp [firstRedex_cons, asValue?] at hr

 theorem map_values (vs : List Value) : List.map value vs = values vs := rfl

 theorem pure_frame_label {n l : Nat} {f : Frame} {cont : Expr} {body after : List Admin}
    (h : PureStep [.frame n f [.label l cont body]] after) : False := by
  generalize he : ([.frame n f [.label l cont body]] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals have hx := congrArg firstRedex he
  all_goals simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
  all_goals simp [firstRedex, asValue?] at hx

 theorem pure_label_call {n : Nat} {cont : Expr} {after : List Admin}
    (h : PureStep [.label n cont [.source (.call ⟨0⟩)]] after) : False := by
  generalize he : ([.label n cont [.source (.call ⟨0⟩)]] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals have hx := congrArg firstRedex he
  all_goals simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
  all_goals simp [firstRedex, asValue?] at hx

 theorem invoke_successor {H : Type} {host : HostSemantics H} {s : Store H} {a : FuncAddr}
    {d : Config H} (h : Step host (config s a .invoke) d) : d = config s a .call := by
  have he := StartInversion.invoke_successor h rfl (defined_lookup s a)
  simpa [config, wrap, outer, NoStart.initial, prepared, function, expression] using he

 theorem call_successor {H : Type} {host : HostSemantics H} {s : Store H} {a : FuncAddr}
    {d : Config H} (h : Step host (config s a .call) d) : d = config s a .host := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    rcases hi.label_inv (p := []) (q := []) rfl with ⟨body, hb, hcode⟩ | ⟨after, hp, _, _, _⟩
    · have he := singleton_call hb rfl (a := a) rfl
      cases d
      simp_all [config, wrap, values]
    · exact (pure_label_call hp).elim
  · exact (pure_frame_label hp).elim

 theorem result_no_step {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {r : Result} {d : Config H} : ¬ Step host ⟨s, f, result r⟩ d := by
  cases r with
  | trap => exact FrameTrap.trap_no_step
  | values vs => intro h; exact h.firstRedex_ne_none (firstRedex_values vs)

 theorem pure_label_trap {n : Nat} {cont : Expr} {after : List Admin}
    (h : PureStep [.label n cont [.trap]] after) : after = [.trap] := by
  generalize he : ([.label n cont [.trap]] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals have hx := congrArg firstRedex he
  all_goals simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
  all_goals simp [firstRedex, asValue?] at hx

 theorem pure_label_values {n : Nat} {cont : Expr} {after : List Admin} {vs : List Value}
    (h : PureStep [.label n cont (values vs)] after) : after = values vs := by
  generalize he : ([.label n cont (values vs)] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals first
    | (obtain ⟨⟨t, b⟩, _, he⟩ := he; cases t <;> cases he)
    | (have hx := congrArg firstRedex he
       simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
       simp [firstRedex, asValue?] at hx)

 theorem pure_label_result {n : Nat} {cont : Expr} {after : List Admin} {r : Result}
    (h : PureStep [.label n cont (result r)] after) : after = result r := by
  cases r with
  | trap => exact pure_label_trap h
  | values vs => exact pure_label_values h

 theorem label_successor {H : Type} {host : HostSemantics H} {s t : Store H} {a : FuncAddr}
    {r : Result} {d : Config H} (h : Step host (config s a (.labelResult t r)) d) :
    d = config s a (.frameResult t r) := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    rcases hi.label_inv (p := []) (q := []) rfl with ⟨body, hb, _⟩ | ⟨after, hp, hs, hfr, hcode⟩
    · exact (result_no_step hb).elim
    · have he := pure_label_result hp
      cases d
      simp_all [config, wrap, values]
  · exact (pure_frame_label hp).elim

 theorem pure_frame_result {n : Nat} {f : Frame} {after : List Admin} {r : Result}
    (h : PureStep [.frame n f (result r)] after) :
    (r = .trap ∨ ∃ vs, r = .values vs ∧ vs.length = n) ∧ after = result r := by
  generalize he : ([.frame n f (result r)] : List Admin) = before at h
  cases r <;> cases h <;> simp_all [result, values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals solve
    | (have hl := congrArg List.length he; simp only [List.length_map] at hl; omega)
    | (obtain ⟨⟨t, b⟩, _, he⟩ := he; cases t <;> cases he)
    | (have hx := congrArg firstRedex he
       simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
       simp [firstRedex, asValue?] at hx)

 theorem frame_successor {H : Type} {host : HostSemantics H} {s t : Store H} {a : FuncAddr}
    {r : Result} {d : Config H} (h : Step host (config s a (.frameResult t r)) d) :
    VoidResult r ∧ d = config s a (.done t r) := by
  obtain ⟨hf, hi | ⟨after, hp, hs, hcode⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨_, _, hb, _⟩ := hi
    exact (result_no_step hb).elim
  · obtain ⟨hr, he⟩ := pure_frame_result hp
    refine ⟨?_, ?_⟩
    · rcases hr with rfl | ⟨vs, rfl, hv⟩
      · trivial
      · simpa [VoidResult] using hv
    · cases d; simp_all [config, values]

 def Reached {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr) (fn : H) :
     Phase H → Prop
  | .invoke | .call | .host => True
  | .labelResult t r | .frameResult t r => host fn (prepared s a).store [] (.returned t r)
  | .done t r => host fn (prepared s a).store [] (.returned t r) ∧ VoidResult r

 theorem reachable {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    {d : Config H} (h : Steps host (config s a .invoke) d) :
    ∃ p, d = config s a p ∧ Reached host s a fn p := by
  induction h with
  | refl => exact ⟨.invoke, rfl, trivial⟩
  | tail _ hs ih =>
    obtain ⟨p, rfl, hr⟩ := ih
    cases p with
    | invoke => exact ⟨.call, invoke_successor hs, trivial⟩
    | call => exact ⟨.host, call_successor hs, trivial⟩
    | host =>
      rcases (parked_step_iff host s a fn hf _).mp hs with ⟨t, r, hh, he⟩ | ⟨_, he⟩
      · exact ⟨.labelResult t r, he, hh⟩
      · exact ⟨.host, he, trivial⟩
    | labelResult t r => exact ⟨.frameResult t r, label_successor hs, hr⟩
    | frameResult t r =>
      obtain ⟨hv, he⟩ := frame_successor hs
      exact ⟨.done t r, he, hr, hv⟩
    | done t r => exact (result_no_step hs).elim

 theorem done_injective {H : Type} {s t u : Store H} {a : FuncAddr} {r q : Result}
    (h : config s a (.done t r) = config s a (.done u q)) : t = u ∧ r = q := by
  refine ⟨congrArg Config.store h, ?_⟩
  have hc := congrArg Config.code h
  have hd := congrArg firstRedex hc
  cases r with
  | trap =>
    cases q with
    | trap => rfl
    | values ws => simp [config, result, firstRedex_cons, asValue?] at hd
  | values vs =>
    cases q with
    | trap => simp [config, result, firstRedex_cons, asValue?] at hd
    | values ws =>
      have hv : Function.Injective (fun v : Value => (value v : Admin)) := by
        intro v w he
        have hh := congrArg asValue? he
        simpa using hh
      exact congrArg Result.values ((List.map_inj_right hv).mp hc)

 theorem result_iff {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (r : Result) :
    Steps host (config s a .invoke) (config s a (.done t r)) ↔
      host fn (prepared s a).store [] (.returned t r) ∧ VoidResult r := by
  constructor
  · intro h
    obtain ⟨p, hp, hr⟩ := reachable host s a fn hf h
    cases p with
    | done u q => obtain ⟨rfl, rfl⟩ := done_injective hp; exact hr
    | _ =>
      have hc := congrArg (fun c : Config H => firstRedex c.code) hp
      cases r <;> simp [config, wrap, NoStart.initial, prepared, result, firstRedex_cons, asValue?] at hc
  · rintro ⟨hh, hr⟩
    exact (trace host s t a fn hf r hh hr).erase

 theorem instantiation_iff {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (module : ModuleInst) (r : Result) :
    Instantiation host s sourceModule [.func a] t module r ↔
      module = instanceFor s a ∧ host fn (prepared s a).store [] (.returned t r) ∧ VoidResult r := by
  constructor
  · intro h
    obtain ⟨p, hp, hm, ht⟩ := h.prepared
    rw [prepare_exact s a] at hp
    cases hp
    subst module
    exact ⟨rfl, (result_iff host s t a fn hf r).mp ht⟩
  · rintro ⟨rfl, hh, hr⟩
    exact ⟨valid, (imports_iff s a).mpr ⟨.host ⟨[], []⟩ fn, hf, rfl⟩,
      prepared s a, prepare_exact s a, rfl, (result_iff host s t a fn hf r).mpr ⟨hh, hr⟩⟩

 theorem post_instantiation_iff {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (hv : ReturnsVoid host fn (prepared s a).store) (Post : Store H → Prop)
    (hp : ReturnsPost host fn (prepared s a).store Post) (module : ModuleInst) (r : Result) :
    Instantiation host s sourceModule [.func a] t module r ↔
      module = instanceFor s a ∧ host fn (prepared s a).store [] (.returned t r) ∧ Post t := by
  rw [instantiation_iff host s t a fn hf module r]
  exact ⟨fun ⟨hm, hh, _⟩ => ⟨hm, hh, hp t r hh⟩,
    fun ⟨hm, hh, _⟩ => ⟨hm, hh, hv t r hh⟩⟩

 theorem parked_blocked_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    FamilyInversion.Terminal host (config s a .host) ↔
      ∀ out, ¬ host fn (prepared s a).store [] out := by
  constructor
  · intro ht out hh
    cases out with
    | returned t r => exact ht _ ((parked_step_iff host s a fn hf _).mpr (.inl ⟨t, r, hh, rfl⟩))
    | diverged => exact ht _ ((parked_step_iff host s a fn hf _).mpr (.inr ⟨hh, rfl⟩))
  · intro hn d hs
    rcases (parked_step_iff host s a fn hf d).mp hs with ⟨t, r, hh, _⟩ | ⟨hh, _⟩
    · exact hn _ hh
    · exact hn _ hh

 theorem frame_terminal_iff {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (r : Result) : FamilyInversion.Terminal host (config s a (.frameResult t r)) ↔ ¬ VoidResult r := by
  constructor
  · intro ht hr; exact ht _ (frame_step host s a t r hr)
  · intro hr d hs; exact hr (frame_successor hs).1

 theorem residual_no_divergence {H : Type} (host : HostSemantics H) (s t : Store H)
    (a : FuncAddr) (r : Result) : ¬ Diverges host (config s a (.labelResult t r)) := by
  intro hd
  obtain ⟨d, hs, hd⟩ := hd.unfold
  rw [label_successor hs] at hd
  obtain ⟨e, hs, hd⟩ := hd.unfold
  rw [(frame_successor hs).2] at hd
  obtain ⟨_, hs, _⟩ := hd.unfold
  exact result_no_step hs

 theorem parked_divergence_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    Diverges host (config s a .host) ↔ host fn (prepared s a).store [] .diverged := by
  constructor
  · intro hd
    obtain ⟨d, hs, hd⟩ := hd.unfold
    rcases (parked_step_iff host s a fn hf d).mp hs with ⟨t, r, _, rfl⟩ | ⟨hh, _⟩
    · exact (residual_no_divergence host s t a r hd).elim
    · exact hh
  · intro hh
    have hs := (parked_step_iff host s a fn hf _).mpr (.inr ⟨hh, rfl⟩)
    exact ⟨fun _ => config s a .host, rfl, fun _ => hs⟩

 theorem divergence_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    Diverges host (config s a .invoke) ↔ host fn (prepared s a).store [] .diverged := by
  constructor
  · intro hd
    obtain ⟨d, hs, hd⟩ := hd.unfold
    rw [invoke_successor hs] at hd
    obtain ⟨d, hs, hd⟩ := hd.unfold
    rw [call_successor hs] at hd
    exact (parked_divergence_iff host s a fn hf).mp hd
  · intro hh
    exact InfiniteTrace.of_steps ((invoke_step host s a).steps.trans (call_step host s a).steps)
      ((parked_divergence_iff host s a fn hf).mpr hh)

 theorem instantiation_diverges_iff {H : Type} (host : HostSemantics H) (s : Store H)
    (a : FuncAddr) (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) :
    InstantiationDiverges host s sourceModule [.func a] ↔ host fn (prepared s a).store [] .diverged := by
  constructor
  · rintro ⟨_, _, p, hp, hd⟩
    rw [prepare_exact s a] at hp
    cases hp
    exact (divergence_iff host s a fn hf).mp hd
  · intro hh
    exact ⟨valid, (imports_iff s a).mpr ⟨.host ⟨[], []⟩ fn, hf, rfl⟩,
      prepared s a, prepare_exact s a, (divergence_iff host s a fn hf).mpr hh⟩

 theorem raw_terminal_cases {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    {d : Config H} (h : Steps host (config s a .invoke) d) (ht : FamilyInversion.Terminal host d) :
    (d = config s a .host ∧ ∀ out, ¬ host fn (prepared s a).store [] out) ∨
    (∃ t r, host fn (prepared s a).store [] (.returned t r) ∧ ¬ VoidResult r ∧
      d = config s a (.frameResult t r)) ∨
    (∃ t r, host fn (prepared s a).store [] (.returned t r) ∧ VoidResult r ∧
      d = config s a (.done t r)) := by
  obtain ⟨p, rfl, hr⟩ := reachable host s a fn hf h
  cases p with
  | invoke => exact (ht _ (invoke_step host s a)).elim
  | call => exact (ht _ (call_step host s a)).elim
  | host => exact .inl ⟨rfl, (parked_blocked_iff host s a fn hf).mp ht⟩
  | labelResult t r => exact (ht _ (label_step host s a t r)).elim
  | frameResult t r => exact .inr (.inl ⟨t, r, hr, (frame_terminal_iff host s t a r).mp ht, rfl⟩)
  | done t r => exact .inr (.inr ⟨t, r, hr.1, hr.2, rfl⟩)

 theorem terminal_cases_of_void {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (hv : ReturnsVoid host fn (prepared s a).store) {d : Config H}
    (h : Steps host (config s a .invoke) d) (ht : FamilyInversion.Terminal host d) :
    (d = config s a .host ∧ ∀ out, ¬ host fn (prepared s a).store [] out) ∨
    (∃ t r, host fn (prepared s a).store [] (.returned t r) ∧ VoidResult r ∧
      d = config s a (.done t r)) := by
  rcases raw_terminal_cases host s a fn hf h ht with hb | ⟨t, r, hh, hn, _⟩ | hd
  · exact .inl hb
  · exact (hn (hv t r hh)).elim
  · exact .inr hd

 theorem unsupported_trace {H : Type} (host : HostSemantics H) (s t : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (r : Result)
    (hh : host fn (prepared s a).store [] (.returned t r)) :
    StepsN host 4 (config s a .invoke) (config s a (.frameResult t r)) :=
  .cons (invoke_step host s a) (.cons (call_step host s a)
    (.cons ((parked_step_iff host s a fn hf _).mpr (.inl ⟨t, r, hh, rfl⟩))
      (.cons (label_step host s a t r) (.refl _))))

 theorem contract_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) : ReturnsVoid host fn (prepared s a).store ↔
    ∀ t r, host fn (prepared s a).store [] (.returned t r) →
      ¬ FamilyInversion.Terminal host (config s a (.frameResult t r)) := by
  simp only [frame_terminal_iff, not_not]
  rfl

 theorem run_sound {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (reply : Option (HostOutcome Func H)) (hr : HostStart.ReplyMatches host fn (prepared s a).store reply)
    (fuel : Nat) (p : Phase H) :
    Steps host (config s a p) (config s a (run reply fuel p).1) := by
  induction fuel generalizing p with
  | zero => exact .refl
  | succ fuel ih =>
    cases p with
    | invoke => exact (invoke_step host s a).steps.trans (ih .call)
    | call => exact (call_step host s a).steps.trans (ih .host)
    | host =>
      cases reply with
      | none => exact .refl
      | some out =>
        cases out with
        | returned t r =>
          exact ((parked_step_iff host s a fn hf _).mpr (.inl ⟨t, r, hr, rfl⟩)).steps.trans
            (ih (.labelResult t r))
        | diverged => exact ((parked_step_iff host s a fn hf _).mpr (.inr ⟨hr, rfl⟩)).steps.trans (ih .host)
    | labelResult t r => exact (label_step host s a t r).steps.trans (ih (.frameResult t r))
    | frameResult t r =>
      cases r with
      | trap => exact (frame_step host s a t .trap trivial).steps.trans (ih (.done t .trap))
      | values vs =>
        cases vs with
        | nil => exact (frame_step host s a t (.values []) rfl).steps.trans (ih (.done t (.values [])))
        | cons v vs => exact .refl
    | done t r => exact .refl
end Silmaril.Wasm.V1.SOS.CallerStart.Proofs

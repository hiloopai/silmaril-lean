module

public import Silmaril.Wasm.V1.SOS.StartInversion.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.StartInversion.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

 theorem context_singleton {H : Type} {host : HostSemantics H}
    {s s' : Store H} {f f' : Frame} {before after : List Admin}
    (h : Step host ⟨s, f, before⟩ ⟨s', f', after⟩)
    {vs : List Value} {tail : List Admin} {x : Admin}
    (he : values vs ++ before ++ tail = [x]) :
    vs = [] ∧ before = [x] ∧ tail = [] := by
  rcases List.append_eq_singleton_iff.mp he with ⟨hb, ht⟩ | ⟨hb, ht⟩
  · obtain ⟨_, hb⟩ := List.append_eq_nil_iff.mp hb
    have hn := h.firstRedex_ne_none
    simp_all
  · rcases List.append_eq_singleton_iff.mp hb with ⟨hv, hb⟩ | ⟨hv, hb⟩
    · have hv' : vs = [] := by simpa [values] using hv
      exact ⟨hv', hb, ht⟩
    · have hn := h.firstRedex_ne_none
      simp_all

 theorem invoke {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) {a : FuncAddr} {ft : FuncType} {module : ModuleInst} {fn : Func}
    (hc : c.code = [.invoke a])
    (hf : c.store.funcs[a.value]? = some (.wasm ft module fn)) :
    d = ⟨c.store, c.frame, [.frame ft.results.length
      ⟨fn.locals.map Value.zero, module⟩
      [.label ft.results.length [] (expression fn.body)]]⟩ := by
  induction h with
  | pure s f hp =>
    exact (hp.firstRedex_ne_invoke a (by simpa only [firstRedex_invoke_cons] using congrArg firstRedex hc)).elim
  | context h vs tail ih =>
    obtain ⟨rfl, hb, rfl⟩ := context_singleton h hc
    simpa [values] using ih hb hf
  | label | frame => simp at hc
  | invokeWasm s f b ft' module' fn' args found arity resultArity =>
    obtain ⟨hargs, haddr, _⟩ := values_cons_inj (ws' := []) rfl rfl hc
    have hab : b = a := by simpa using haddr
    subst b
    change s.funcs[a.value]? = _ at hf
    rw [found] at hf
    cases hf
    subst args
    rfl
  | invokeHost s s' f b ft' fn' args r found arity behavior =>
    obtain ⟨_, haddr, _⟩ := values_cons_inj (ws' := []) rfl rfl hc
    have hab : b = a := by simpa using haddr
    subst b
    rw [found] at hf
    cases hf
  | invokeHostDiverges s f b ft' fn' args found arity behavior =>
    obtain ⟨_, haddr, _⟩ := values_cons_inj (ws' := []) rfl rfl hc
    have hab : b = a := by simpa using haddr
    subst b
    rw [found] at hf
    cases hf
  | _ =>
    have hr := congrArg firstRedex hc
    simp only [firstRedex_invoke_cons, firstRedex_value_cons] at hr
    simp [firstRedex_cons, asValue?] at hr

 theorem nop {H : Type} {host : HostSemantics H} {c d : Config H}
    (h : Step host c d) (hc : c.code = [.source .nop]) :
    d = ⟨c.store, c.frame, []⟩ := by
  induction h with
  | pure s f hp =>
    cases hp <;> simp_all [values, value]
  | context h vs tail ih =>
    obtain ⟨rfl, hb, rfl⟩ := context_singleton h hc
    simpa [values] using ih hb
  | _ =>
    have hr := congrArg firstRedex hc
    simp only [firstRedex_append, firstRedex_values, Option.none_or,
      firstRedex_value_cons] at hr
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

 theorem pure_label_nop {n : Nat} {cont : Expr} {after : List Admin}
    (h : PureStep [.label n cont [.source .nop]] after) : False := by
  generalize he : ([.label n cont [.source .nop]] : List Admin) = before at h
  cases h <;> simp_all [values, value]
  all_goals obtain ⟨_, _, he⟩ := he
  all_goals have hx := congrArg firstRedex he
  all_goals simp only [map_values, firstRedex_append, firstRedex_values, Option.none_or] at hx
  all_goals simp [firstRedex, asValue?] at hx

 theorem pure_label_empty {n : Nat} {cont : Expr} {after : List Admin}
    (h : PureStep [.label n cont []] after) : after = [] := by
  generalize he : ([.label n cont []] : List Admin) = before at h
  cases h <;> simp_all [values, value]

 theorem framed_label {H : Type} {host : HostSemantics H} {s : Store H}
    {outer inner : Frame} {n l : Nat} {cont : Expr} {body : List Admin} {d : Config H}
    (h : Step host ⟨s, outer, [.frame n inner [.label l cont body]]⟩ d) :
    ∃ s' fr code, d = ⟨s', outer, [.frame n fr code]⟩ ∧
      Step host ⟨s, inner, [.label l cont body]⟩ ⟨s', fr, code⟩ := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    refine ⟨d.store, fr, code, ?_, hi⟩
    cases d
    simp_all [values]
  · exact (pure_frame_label hp).elim

 theorem label_nop {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {n : Nat} {cont : Expr} {d : Config H}
    (h : Step host ⟨s, f, [.label n cont [.source .nop]]⟩ d) :
    d = ⟨s, f, [.label n cont []]⟩ := by
  rcases h.label_inv (p := []) (q := []) rfl with ⟨body, hi, hc⟩ | ⟨after, hp, _, _, _⟩
  · have hd := nop hi rfl
    cases d
    simp_all [values]
  · exact (pure_label_nop hp).elim

 theorem label_empty {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {n : Nat} {cont : Expr} {d : Config H}
    (h : Step host ⟨s, f, [.label n cont []]⟩ d) : d = ⟨s, f, []⟩ := by
  rcases h.label_inv (p := []) (q := []) rfl with ⟨body, hi, _⟩ | ⟨after, hp, hs, hf, hc⟩
  · exact (hi.firstRedex_ne_none rfl).elim
  · have ha := pure_label_empty hp
    cases d
    simp_all [values]

 theorem stage0 {H : Type} {host : HostSemantics H} {s : Store H} {d : Config H}
    (h : Step host (NopStart.state s 0) d) : d = NopStart.state s 1 := by
  have hf : (NopStart.prepared s).store.funcs[s.funcs.length]? =
      some (.wasm ⟨[], []⟩ (NopStart.instanceFor s) NopStart.function) := by
    simp [NopStart.prepared]
  simpa [NopStart.state, NopStart.outer, NopStart.function, NoStart.initial,
    NopStart.prepared, expression] using invoke h rfl hf

 theorem stage1 {H : Type} {host : HostSemantics H} {s : Store H} {d : Config H}
    (h : Step host (NopStart.state s 1) d) : d = NopStart.state s 2 := by
  obtain ⟨s', fr, code, hd, hi⟩ := framed_label h
  have hi' := label_nop hi
  cases hi'
  exact hd

 theorem stage2 {H : Type} {host : HostSemantics H} {s : Store H} {d : Config H}
    (h : Step host (NopStart.state s 2) d) : d = NopStart.state s 3 := by
  obtain ⟨s', fr, code, hd, hi⟩ := framed_label h
  have hi' := label_empty hi
  cases hi'
  exact hd

 theorem stage3 {H : Type} {host : HostSemantics H} {s : Store H} {d : Config H}
    (h : Step host (NopStart.state s 3) d) : d = NopStart.state s 4 := by
  have he := (EmptyFrame.step_iff_native host (c := NopStart.state s 3) rfl).mpr h
  simpa [EmptyFrame.step, NopStart.state] using he.symm

 theorem stage4 {H : Type} {host : HostSemantics H} {s : Store H} {d : Config H}
    (h : Step host (NopStart.state s 4) d) : False := h.firstRedex_ne_none rfl

 theorem reachable {H : Type} {host : HostSemantics H} {s : Store H} {d : Config H}
    (h : Steps host (NopStart.state s 0) d) : ∃ i ≤ 4, d = NopStart.state s i := by
  induction h with
  | refl => exact ⟨0, by omega, rfl⟩
  | tail h hs ih =>
    obtain ⟨i, hi, rfl⟩ := ih
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, stage0 hs⟩
    · exact ⟨2, by omega, stage1 hs⟩
    · exact ⟨3, by omega, stage2 hs⟩
    · exact ⟨4, by omega, stage3 hs⟩
    · exact (stage4 hs).elim

 theorem terminal_result {H : Type} {host : HostSemantics H} {s after : Store H}
    {f : Frame} {r : Result}
    (h : Steps host (NopStart.state s 0) ⟨after, f, result r⟩) :
    after = (NopStart.prepared s).store ∧ f = NopStart.outer s ∧ r = .values [] := by
  obtain ⟨i, hi, hd⟩ := reachable h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl
  all_goals have hc := congrArg (fun c : Config H => firstRedex c.code) hd
  all_goals cases r <;> simp [result, NopStart.state, NoStart.initial, NopStart.prepared] at hc
  have he := congrArg Config.code hd
  have hs := congrArg Config.store hd
  have hf := congrArg Config.frame hd
  simp [result, NopStart.state, values] at he
  subst he
  exact ⟨hs, hf, rfl⟩

 theorem no_divergence {H : Type} (host : HostSemantics H) (s : Store H) :
    ¬ Diverges host (NopStart.state s 0) := by
  intro h
  obtain ⟨a, ha, h⟩ := h.unfold
  have he := stage0 ha
  subst a
  obtain ⟨a, ha, h⟩ := h.unfold
  have he := stage1 ha
  subst a
  obtain ⟨a, ha, h⟩ := h.unfold
  have he := stage2 ha
  subst a
  obtain ⟨a, ha, h⟩ := h.unfold
  have he := stage3 ha
  subst a
  obtain ⟨a, ha, _⟩ := h.unfold
  exact stage4 ha

 theorem instantiation_iff {H : Type} (host : HostSemantics H) (s : Store H)
    (after : Store H) (module : ModuleInst) (r : Result) :
    Instantiation host s NopStart.sourceModule [] after module r ↔
      after = (NopStart.prepared s).store ∧ module = (NopStart.prepared s).module ∧
        r = .values [] := by
  constructor
  · intro h
    obtain ⟨p, hp, hm, ht⟩ := h.prepared
    rw [NopStart.prepare_exact s] at hp
    cases hp
    subst module
    have hr := terminal_result ht
    exact ⟨hr.1, rfl, hr.2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact NopStart.instantiated host s

 theorem step_iff {H : Type} (host : HostSemantics H) (s : Store H) {i : Nat}
    (hi : i < 4) (d : Config H) :
    Step host (NopStart.state s i) d ↔ d = NopStart.state s (i + 1) := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl
  · exact ⟨stage0, fun h => h ▸ NopStart.invoke_step host s⟩
  · exact ⟨stage1, fun h => h ▸ NopStart.nop_step host s⟩
  · exact ⟨stage2, fun h => h ▸ NopStart.label_step host s⟩
  · exact ⟨stage3, fun h => h ▸ NopStart.frame_step host s⟩

 theorem no_stutter {H : Type} (host : HostSemantics H) (s : Store H) {i : Nat}
    (hi : i ≤ 4) : ¬ Step host (NopStart.state s i) (NopStart.state s i) := by
  intro h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl
  · have he := congrArg Config.code (stage0 h)
    simp [NopStart.state, NoStart.initial, NopStart.prepared] at he
  · have he := congrArg Config.code (stage1 h)
    simp [NopStart.state] at he
  · have he := congrArg Config.code (stage2 h)
    simp [NopStart.state] at he
  · have he := congrArg Config.code (stage3 h)
    simp [NopStart.state] at he
  · exact stage4 h
end Silmaril.Wasm.V1.SOS.StartInversion.Proofs

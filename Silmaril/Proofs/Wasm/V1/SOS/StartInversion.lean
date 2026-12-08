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
end Silmaril.Wasm.V1.SOS.StartInversion.Proofs

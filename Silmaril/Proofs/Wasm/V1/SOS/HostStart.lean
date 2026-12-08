module

public import Silmaril.Wasm.V1.SOS.HostStart.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostStart.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.Validation

 theorem valid : ModuleValid sourceModule where
  types := by simp [sourceModule, FuncTypeValid]
  imports := by
    intro i hi
    simp only [sourceModule, List.mem_singleton] at hi
    subst i
    exact ⟨.func ⟨[], []⟩, rfl, by simp [ExternTypeValid, FuncTypeValid]⟩
  functions := by simp [sourceModule]
  tables := by simp [sourceModule]
  memories := by simp [sourceModule]
  globals := by simp [sourceModule]
  elements := by simp [sourceModule]
  data := by simp [sourceModule]
  start := by simp [sourceModule, StartValid, moduleContext, Idx.toNat]
  exports := by simp [sourceModule]
  uniqueExports := by simp [sourceModule]
  singleTable := by simp [sourceModule, moduleContext]
  singleMemory := by simp [sourceModule, moduleContext]

 theorem imports_iff {H : Type} (s : Store H) (a : FuncAddr) :
    ImportsMatch s sourceModule [.func a] ↔
      ∃ fn, s.funcs[a.value]? = some fn ∧ fn.type = ⟨[], []⟩ := by
  constructor
  · intro h
    cases h
    rename_i hh _
    obtain ⟨et, ht, he⟩ := hh
    simp [sourceModule, importType?, Idx.toNat] at ht
    subst et
    cases he with | func a fn ft hf ht => exact ⟨fn, hf, ht⟩
  · rintro ⟨fn, hf, ht⟩
    exact .cons ⟨.func ⟨[], []⟩, rfl, .func a fn _ hf ht⟩ .nil

 theorem prepare_exact {H : Type} (s : Store H) (a : FuncAddr) :
    prepare? s sourceModule [.func a] = some (prepared s a) := by
  simp [prepare?, allocate?, sourceModule, importedInstance, addresses, prepared, instanceFor, Idx.toNat]

 theorem finished_no_step {H : Type} {host : HostSemantics H} {s : Store H}
    {a : FuncAddr} {r : Result} {d : Config H} : ¬ Step host (finished s a r) d := by
  cases r with
  | trap => exact FrameTrap.trap_no_step
  | values vs =>
    intro h
    exact h.firstRedex_ne_none (firstRedex_values vs)

 theorem finished_injective {H : Type} {s t : Store H} {a : FuncAddr} {r q : Result}
    (h : finished s a r = finished t a q) : s = t ∧ r = q := by
  refine ⟨congrArg Config.store h, ?_⟩
  have hc := congrArg Config.code h
  have hd := congrArg firstRedex hc
  cases r with
  | trap => cases q <;> simp_all [finished, result]
  | values vs =>
    cases q with
    | trap => simp [finished, result] at hd
    | values ws =>
      have hv : Function.Injective (fun v : Value => (value v : Admin)) := by
        intro v w he
        have hh := congrArg asValue? he
        simpa using hh
      have he : vs = ws := List.map_injective hv (by simpa [finished, result, values] using hc)
      exact congrArg Result.values he

 theorem step_iff {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (d : Config H) :
    Step host (initial s a) d ↔
      (∃ after r, host fn s [] (.returned after r) ∧ d = finished after a r) ∨
      (host fn s [] .diverged ∧ d = initial s a) := by
  have hc : CalloutAt (initial s a) (callout a fn) := ⟨rfl, hf, rfl⟩
  rw [hc.step_iff, Answer.iff]
  rfl

 theorem finished_ne_initial {H : Type} (s t : Store H) (a : FuncAddr) (r : Result) :
    finished t a r ≠ initial s a := by
  intro h
  have hc := congrArg (fun c : Config H => firstRedex c.code) h
  cases r <;> simp [finished, initial, NoStart.initial, prepared, result] at hc

 theorem steps_cases {H : Type} (host : HostSemantics H) (s : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    {d : Config H} (h : Steps host (initial s a) d) :
    d = initial s a ∨ ∃ after r, host fn s [] (.returned after r) ∧ d = finished after a r := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hs ih =>
    rcases ih with rfl | ⟨after, r, _, rfl⟩
    · rcases (step_iff host s a fn hf _).mp hs with hr | ⟨_, he⟩
      · exact .inr hr
      · exact .inl he
    · exact (finished_no_step hs).elim

 theorem result_iff {H : Type} (host : HostSemantics H) (s after : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn)) (r : Result) :
    Steps host (initial s a) (finished after a r) ↔ host fn s [] (.returned after r) := by
  constructor
  · intro h
    rcases steps_cases host s a fn hf h with he | ⟨t, q, hr, he⟩
    · exact (finished_ne_initial s after a r he).elim
    · obtain ⟨rfl, rfl⟩ := finished_injective he
      exact hr
  · intro h
    exact ((step_iff host s a fn hf _).mpr (.inl ⟨after, r, h, rfl⟩)).steps

 theorem instantiation_iff {H : Type} (host : HostSemantics H) (s after : Store H) (a : FuncAddr)
    (fn : H) (hf : s.funcs[a.value]? = some (.host ⟨[], []⟩ fn))
    (module : ModuleInst) (r : Result) :
    Instantiation host s sourceModule [.func a] after module r ↔
      module = instanceFor a ∧ host fn s [] (.returned after r) := by
  constructor
  · intro h
    obtain ⟨p, hp, hm, ht⟩ := h.prepared
    rw [prepare_exact s a] at hp
    cases hp
    subst module
    exact ⟨rfl, (result_iff host s after a fn hf r).mp ht⟩
  · rintro ⟨rfl, hr⟩
    refine ⟨valid, (imports_iff s a).mpr ⟨.host ⟨[], []⟩ fn, hf, rfl⟩,
      prepared s a, prepare_exact s a, rfl, ?_⟩
    exact (result_iff host s after a fn hf r).mpr hr
end Silmaril.Wasm.V1.SOS.HostStart.Proofs

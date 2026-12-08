module

public import Silmaril.Wasm.V1.SOS.NoStart.Defs

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NoStart.Proofs
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution

 theorem ready_iff {H : Type} {s : Store H} {m : Module} {p : Prepared H} :
    prepare s m = .ready p ↔ admitted m ∧ prepare? s m [] = some p := by
  unfold prepare admitted
  split
  · rename_i ha
    have ha' : m.imports = [] ∧ m.start = none := by simpa using ha
    cases hp : prepare? s m [] <;> simp_all
  · rename_i ha
    simp_all

 theorem failure_iff {H : Type} {s : Store H} {m : Module} :
    prepare s m = .preparationFailure ↔ admitted m ∧ prepare? s m [] = none := by
  unfold prepare admitted
  split
  · rename_i ha
    have ha' : m.imports = [] ∧ m.start = none := by simpa using ha
    cases hp : prepare? s m [] <;> simp_all
  · rename_i ha
    simp_all

 theorem failure_no_instantiation {H : Type} (host : HostSemantics H)
    {s after : Store H} {m : Module} {module : ModuleInst} {outcome : Result}
    (hf : prepare s m = .preparationFailure) :
    ¬ Instantiation host s m [] after module outcome := by
  intro h
  obtain ⟨p, hp, _⟩ := h.prepared
  rw [(failure_iff.mp hf).2] at hp
  cases hp

 theorem start_empty {H : Type} {s : Store H} {m : Module} {p : Prepared H}
    (hm : m.start = none) (hp : prepare? s m [] = some p) : p.start = [] := by
  unfold prepare? at hp
  simp only [hm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hp
  obtain ⟨⟨allocated, module⟩, _, elems, _, data, _, start, hstart, hp⟩ := hp
  cases hstart
  cases hp
  rfl

 theorem empty_steps {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {d : Config H} (h : Steps host ⟨s, f, []⟩ d) : d = ⟨s, f, []⟩ := by
  rcases h.cases_head with he | ⟨c, hs, _⟩
  · exact he.symm
  · exact (hs.firstRedex_ne_none rfl).elim

 theorem instantiation_iff {H : Type} (host : HostSemantics H) {s after : Store H}
    {m : Module} {p : Prepared H} {module : ModuleInst} {outcome : Result}
    (hv : Validation.ModuleValid m) (hp : prepare s m = .ready p) :
    Instantiation host s m [] after module outcome ↔
      after = p.store ∧ module = p.module ∧ outcome = .values [] := by
  obtain ⟨⟨hi, hn⟩, hprep⟩ := ready_iff.mp hp
  have hs := start_empty hn hprep
  constructor
  · intro h
    obtain ⟨q, hq, hmod, ht⟩ := h.prepared
    rw [hprep] at hq
    cases hq
    rw [hs] at ht
    have he := empty_steps ht
    have hstore := congrArg Config.store he
    have hcode := congrArg Config.code he
    have hout : outcome = .values [] := by
      cases outcome with
      | values vs =>
        simp [result, values] at hcode
        subst vs; rfl
      | trap => simp [result] at hcode
    exact ⟨hstore, hmod.symm, hout⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨hv, ?_, p, hprep, rfl, ?_⟩
    · simp [ImportsMatch, hi]
    · simpa [initial, hs, result, values] using
        (Relation.ReflTransGen.refl : Steps host (initial p) (initial p))
end Silmaril.Wasm.V1.SOS.NoStart.Proofs

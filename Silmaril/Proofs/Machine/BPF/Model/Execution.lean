module

public import Silmaril.Machine.BPF.Model.Defs

public section

namespace Silmaril.Proofs.Machine.BPF.Model

open Silmaril.Machine.BPF.Model

variable {P S E R F W Q A T S' E' R' F' : Type}
variable {src : System S E R F} {dst : System S' E' R' F'}
variable {state : S → S'} {label : E → E'} {ret : R → R'} {fault : F → F'}

theorem path (h : Simulation src dst state label ret fault)
    {s t es} (hp : Path src s es t) : Path dst (state s) (es.map label) (state t) := by
  induction hp with
  | nil => exact .nil _
  | cons he _ ih => exact .cons (h.step he) ih

theorem runs (h : Simulation src dst state label ret fault)
    {s r} (hr : src.Runs s r) : dst.Runs (state s) (r.map label ret fault) := by
  cases r with
  | finite es result =>
    obtain ⟨t, hp, hf⟩ := hr
    exact ⟨state t, path h hp, h.final hf⟩
  | diverges es =>
    obtain ⟨ss, h₀, hs⟩ := hr
    exact ⟨fun n => state (ss n), congrArg state h₀, fun n => h.step (hs n)⟩

variable (vm : VM P S Q A R F) (env : Env W Q A) (p : P)

theorem embed :
    Simulation (vm.single env p) (vm.concurrent env (fun _ : Unit => p))
      singleton tag singleton tag := by
  constructor
  · intro x e y h
    exact ⟨h, fun _ hn => (hn rfl).elim⟩
  · rintro x _ ⟨o, ho, rfl⟩
    cases o with
    | returned => exact ⟨rfl, fun _ => ho⟩
    | faulted => exact ho
    | ub => exact ⟨(), ho⟩

theorem unembed :
    Simulation (vm.concurrent env (fun _ : Unit => p)) (vm.single env p)
      project Prod.snd project Prod.snd := by
  constructor
  · intro x e y h
    exact h.1
  · intro x r h
    cases r with
    | returned v =>
      exact ⟨.returned (v.1 ()), h.2 (), congrArg (fun w => Result.returned (F := F) (v.1 (), w)) h.1⟩
    | faulted f => exact ⟨.faulted f.2, h, rfl⟩
    | ub =>
      obtain ⟨_, hj⟩ := h
      exact ⟨.ub, hj, rfl⟩

theorem singleton_iff (s : S × W) (r : Run (Event Q A) (R × W) F) :
    (vm.concurrent env (fun _ : Unit => p)).Runs (singleton s) (r.map tag singleton tag) ↔
      (vm.single env p).Runs s r := by
  constructor
  · intro h
    have back := runs (unembed vm env p) h
    have cancel : (r.map tag singleton tag).map Prod.snd project Prod.snd = r := by
      cases r with
      | finite es o =>
        cases o <;>
          simp [Run.map, Result.map, Function.comp_def, tag, project, Machine.BPF.Model.singleton]
      | diverges => rfl
    rw [cancel] at back
    exact back
  · exact runs (embed vm env p)

theorem single_step_mono {small large : Env W Q A}
    (h : ∀ w q a w', small w q a w' → large w q a w')
    {x e y} (he : (vm.single small p).step x e y) : (vm.single large p).step x e y := by
  unfold VM.single at *
  cases hn : vm.next p x.1 <;> simp only [hn] at he ⊢
  · exact he
  · obtain ⟨a, ha, he, hy⟩ := he
    exact ⟨a, h _ _ _ _ ha, he, hy⟩

end Silmaril.Proofs.Machine.BPF.Model

module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Thms
import Silmaril.Wasm.Execution.ForthEngine.Run.Reduction.Thms
import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Loops

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs

open Core
open ForthEngine.Run (Executes status)
variable {S T : Type} {f : Transition S Step.Basic Result} {g : Transition T Step.Basic Result}
  {R : S → T → Prop} {i : Option (S → S)} {j : Option (T → T)}

theorem command_forward
    (forth : ∀ {s t q s' a}, R s t → f s q s' a → ∃ t', g t q t' a ∧ R s' t')
    (init : Option.Rel (fun u v => ∀ s t, R s t → R (u s) (v t)) i j)
    {x y c x' r} (hr : R x y) (h : command f i x c x' r) :
    ∃ y', command g j y c y' r ∧ R x' y' := by
  have loop {fuel k a} (run : Executes (fun x => f x .step) fuel k x x' a) :
      ∃ y', Executes (fun x => g x .step) fuel k y y' a ∧ R x' y' :=
    run.simulate (fun rep step => forth rep step) hr
  cases c with
  | basic b =>
    obtain ⟨a, h, rfl⟩ := h
    obtain ⟨_, h', hr'⟩ := forth hr h
    exact ⟨_, ⟨a, h', rfl⟩, hr'⟩
  | run _ | drive =>
    obtain ⟨k, a, h, rfl⟩ := h
    obtain ⟨_, h', hr'⟩ := loop h
    exact ⟨_, ⟨k, a, h', rfl⟩, hr'⟩
  | «initialize» =>
    cases init with
    | none =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, ⟨rfl, rfl⟩, hr⟩
    | some inv =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, ⟨rfl, rfl⟩, inv _ _ hr⟩

theorem command_exact (basic : Exact f g R)
    (init : Option.Rel (fun u v => ∀ s t, R s t → R (u s) (v t)) i j) :
    Exact (command f i) (command g j) R := by
  have symm : Option.Rel (fun v u => ∀ t s, R s t → R (u s) (v t)) j i := by
    cases init with
    | none => exact .none
    | some inv => exact .some (fun t s h => inv s t h)
  exact ⟨command_forward (f := f) (g := g) basic.forward init,
    command_forward (f := g) (g := f) (R := fun t s => R s t) basic.backward symm⟩

open Numerics SingleThreaded.Det
variable {H : Type} {P : Profile} {host : HostSemantics H} {mi : ModuleInst}
  {n base : Nat} {bodies : Module.Bodies} {s t : Store H} {r : Reply}
  {install : Option (Store H → Store H)} {repr : S → Store H → Prop}

theorem absent_iff {q : Request} (bad : Game.Accept.exportFunc? mi q.name = none) :
    Call P host mi s q t r ↔ t = s ∧ r = .rejected := by
  have reject : ¬ ∃ a, Admitted mi s q a := by
    rintro ⟨_, name, _⟩
    rw [bad] at name
    cases name
  constructor
  · intro h
    cases h with
    | reject _ => exact ⟨rfl, rfl⟩
    | invoke ok _ => exact (reject ⟨_, ok⟩).elim
  · rintro ⟨rfl, rfl⟩
    exact .reject reject

theorem named_iff (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies)
    (init : named P host mi s .initialize t r ↔
      command (invoked P host base) install s .initialize t r) (c : Cmd) :
    named P host mi s c t r ↔ command (invoked P host base) install s c t r := by
  cases c with
  | basic _ => exact Engine.basic_iff hs.installed
  | run fuel => exact Engine.run_iff hh hs code fuel
  | drive => exact Engine.drive_iff hh hs code
  | «initialize» => exact init

theorem direct_iff (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies)
    (absent : Game.Accept.exportFunc? mi "initialize" = none) {cs : List Cmd} {rs : List Reply} :
    Session.Run (command (invoked P host base) none) s cs t rs ↔
      Session.Run (Call P host mi) s (cs.map Cmd.encode) t rs := by
  rw [← Session.Run.map_iff]
  induction cs generalizing s rs with
  | nil => constructor <;> intro h <;> cases h <;> exact .nil _
  | cons c cs ih =>
    have heads {u a} : named P host mi s c u a ↔ command (invoked P host base) none s c u a :=
      named_iff (install := none) hh hs code (absent_iff (q := Cmd.initialize.encode) absent) c
    constructor
    · intro h
      cases h with | cons head tail =>
        have call := heads.mpr head
        exact .cons call ((ih (hs.after hh call)).mp tail)
    · intro h
      cases h with | cons head tail =>
        exact .cons (heads.mp head) ((ih (hs.after hh head)).mpr tail)

theorem lift_exact (hh : host = noHost ∨ HostOk host) (code : Loops n bodies)
    (resident : ∀ {x s}, repr x s → Resident mi n base bodies s)
    (basic : Exact f (invoked P host base) repr)
    (init : Option.Rel (fun u v => ∀ x s, repr x s → repr (u x) (v s)) i install)
    (entry : ∀ {x s t r}, repr x s → (named P host mi s .initialize t r ↔
      command (invoked P host base) install s .initialize t r)) :
    Exact (command f i) (named P host mi) repr := by
  have h := command_exact basic init
  constructor
  · intro x s c y a inv step
    obtain ⟨_, run, post⟩ := h.forward inv step
    exact ⟨_, (named_iff hh (resident inv) code (entry inv) c).mpr run, post⟩
  · intro x s c t a inv step
    exact h.backward inv ((named_iff hh (resident inv) code (entry inv) c).mp step)

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs

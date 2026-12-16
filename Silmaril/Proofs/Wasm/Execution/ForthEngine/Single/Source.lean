module

public import Silmaril.Wasm.Execution.ForthEngine.Single.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Exact

/-! Reduce the source transition to the independent machine and its observations. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Single.Proofs

open Core Numerics SingleThreaded.Det

variable {H W : Type} {P : Profile} {host : HostSemantics H} {e : Engine}
  {view : Store H → W} {inv : Store H → Prop} {provider : Machine.Provider W Nat}
  {x y : State W} {s t : Store H} {mi : MemInst} {im : Image} {op : Step.Basic} {r : Result}

theorem empty_contract (P : Profile) (host : HostSemantics H) (hw : e.words = []) :
    Contract P host e (fun _ => ()) (fun _ => True) emptyProvider := by
  constructor
  · exact fun _ _ => ⟨True.intro, rfl⟩
  · intro _ _ _ _ _ _ _ _ entry
    simp [hw] at entry
  · intro _ _ _ _ _ _ _ _ entry
    simp [hw] at entry

theorem step_iff :
    basic P e provider x .step y r ↔ y.ready = x.ready ∧ ∃ refuse sig,
      Machine.Transition e.bounds (fun _ => Builtin.arity e.words x.ready) provider
        (e.permit P x.pages refuse) x.config y.config sig ∧ Builtin.Source.result sig = r := by
  constructor
  · rintro ⟨refuse, ready, sig, run, hr⟩
    exact ⟨ready, refuse, sig, run, hr⟩
  · rintro ⟨ready, refuse, sig, run, hr⟩
    exact ⟨refuse, ready, sig, run, hr⟩

theorem basic_local_iff {dest : Bool → Machine.State × Status}
    (done : ∀ refuse, op.source e.bounds (e.env P x refuse) x.vm = .inl (.done (dest refuse))) :
    basic P e provider x op y r ↔
      ∃ refuse, y = x.afterLocal (dest refuse) ∧ r = .values [.i32 (dest refuse).2.code] := by
  simp only [basic, done]
  constructor
  · rintro ⟨refuse, ready, sig, run, hr⟩
    generalize hd : y.config = endState at run
    cases run
    refine ⟨refuse, ?_, hr.symm⟩
    cases x; cases y
    simp only [State.config, Machine.Config.mk.injEq, Machine.Action.pagesAfter] at hd
    simp [State.afterLocal, hd.1, hd.2.1, hd.2.2]
    exact ready
  · rintro ⟨refuse, rfl, rfl⟩
    exact ⟨refuse, rfl, .status _, .local _, rfl⟩

private theorem empty_action (hw : e.words = []) (refuse : Bool) :
    Machine.openStep e.bounds (e.env P x refuse) x.vm =
      .done (Machine.step e.bounds (e.env P x refuse) x.vm) := by
  have localAction : ∃ v, Machine.openStep e.bounds (e.env P x refuse) x.vm = .done v := by
    unfold Machine.openStep
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · rename_i o _
        cases o <;> try exact ⟨_, rfl⟩
        simp [Machine.dispatch, Machine.preflight, Engine.env, Builtin.arity, Builtin.lookup, hw]
  obtain ⟨v, eq⟩ := localAction
  rw [Machine.step, eq]
  rfl

theorem empty_step_iff (hw : e.words = []) :
    basic P e provider x .step y r ↔
      ∃ refuse, let dest := Machine.step e.bounds (e.env P x refuse) x.vm
        y = x.afterLocal dest ∧ r = .values [.i32 dest.2.code] := by
  apply basic_local_iff
  intro refuse
  exact congrArg Sum.inl (empty_action hw refuse)

theorem empty_deterministic_iff {o : GrowKind → Nat → Nat → Nat → Bool} (hw : e.words = []) :
    basic (.deterministic o) e provider x .step y r ↔
      let dest := Machine.step e.bounds (e.env (.deterministic o) x false) x.vm
      y = x.afterLocal dest ∧ r = .values [.i32 dest.2.code] := by
  rw [empty_step_iff hw]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨false, h⟩⟩

theorem empty_invocation {o : GrowKind → Nat → Nat → Nat → Bool} {x : State Unit}
    (hh : host = noHost ∨ HostOk host) (hb : e.bounds.valid) (hw : e.words = [])
    (old : Rep e (fun _ => ()) (fun _ => True) x s) :
    let dest := Machine.step e.bounds (e.env (.deterministic o) x false) x.vm
    let answer := Result.values [.i32 dest.2.code]
    (∃ t, Session.Engine.invoked (.deterministic o) host e.base s .step t answer) ∧
    ∀ t r, Session.Engine.invoked (.deterministic o) host e.base s .step t r →
      r = answer ∧ Rep e (fun _ => ()) (fun _ => True) (x.afterLocal dest) t := by
  intro dest answer
  have both := exact_basic hh hb (empty_contract (.deterministic o) host hw)
  have src : basic (.deterministic o) e emptyProvider x .step (x.afterLocal dest) answer :=
    (empty_deterministic_iff hw).mpr ⟨rfl, rfl⟩
  obtain ⟨t, run, _⟩ := both.forward old src
  refine ⟨⟨t, run⟩, ?_⟩
  intro u r call
  obtain ⟨_, src', post⟩ := both.backward old call
  obtain ⟨rfl, eq⟩ := (empty_deterministic_iff hw).mp src'
  exact ⟨eq, post⟩

end Silmaril.Wasm.Execution.ForthEngine.Single.Proofs

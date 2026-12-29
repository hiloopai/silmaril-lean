module

public import Silmaril.Wasm.Execution.ForthEngine.Single.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Exact
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Single.Source

/-! # Exact finite invocations of the installed resident interpreter -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Single

open Core Numerics SingleThreaded.Det

variable {H W : Type} {P : Profile} {host : HostSemantics H} {e : Engine}
  {view : Store H → W} {inv : Store H → Prop} {provider : Machine.Provider W Nat}
  {x y : State W} {s t : Store H} {op : Step.Basic} {r : Result}

theorem Rep.mem_member (h : Rep e view inv x s) : e.ma ∈ e.instance_.mems :=
  List.mem_of_getElem? h.mem

/-- Every source answer has a matching installed Core invocation. Conversely,
every finite Core answer has a matching source transition. Both directions
reestablish the full representation, including after a trap or throw. -/
theorem exact_basic (hh : host = noHost ∨ HostOk host) (hb : e.bounds.valid)
    (contract : Contract P host e view inv provider) :
    Session.Exact (basic P e provider) (Session.Engine.invoked P host e.base) (Rep e view inv) :=
  Proofs.exact_basic hh hb contract

/-! ## Source reductions -/

/-- Specializing to step gives the open machine transition, with the current
word availability, growth decision and provider state. -/
theorem step_iff :
    basic P e provider x .step y r ↔ y.ready = x.ready ∧ ∃ refuse sig,
      Machine.Transition e.bounds (fun _ => Builtin.arity e.words x.ready) provider
        (e.permit P x.pages refuse) x.config y.config sig ∧ Builtin.Source.result sig = r :=
  Proofs.step_iff

theorem basic_value_iff {v : Val}
    (value : ∀ refuse, op.source e.bounds (e.env P x refuse) x.vm = .inr v) :
    basic P e provider x op y r ↔ y = x ∧ r = .values [v] := by
  simp [basic, value]

theorem basic_local_iff {dest : Bool → Machine.State × Status}
    (done : ∀ refuse, op.source e.bounds (e.env P x refuse) x.vm = .inl (.done (dest refuse))) :
    basic P e provider x op y r ↔
      ∃ refuse, y = x.afterLocal (dest refuse) ∧ r = .values [.i32 (dest refuse).2.code] :=
  Proofs.basic_local_iff done

/-- No provider behavior is assumed or required for an empty dictionary. -/
theorem empty_contract (P : Profile) (host : HostSemantics H) (hw : e.words = []) :
    Contract P host e (fun _ => ()) (fun _ => True) emptyProvider :=
  Proofs.empty_contract P host hw

theorem empty_step_iff (hw : e.words = []) :
    basic P e provider x .step y r ↔
      ∃ refuse, let dest := Machine.step e.bounds (e.env P x refuse) x.vm
        y = x.afterLocal dest ∧ r = .values [.i32 dest.2.code] :=
  Proofs.empty_step_iff hw

theorem empty_deterministic_iff {o : GrowKind → Nat → Nat → Nat → Bool} (hw : e.words = []) :
    basic (.deterministic o) e provider x .step y r ↔
      let dest := Machine.step e.bounds (e.env (.deterministic o) x false) x.vm
      y = x.afterLocal dest ∧ r = .values [.i32 dest.2.code] :=
  Proofs.empty_deterministic_iff hw

/-- The computed answer is attained. Every finite answer has that status and post-state. -/
theorem empty_invocation {o : GrowKind → Nat → Nat → Nat → Bool} {x : State Unit}
    (hh : host = noHost ∨ HostOk host) (hb : e.bounds.valid) (hw : e.words = [])
    (old : Rep e (fun _ => ()) (fun _ => True) x s) :
    let dest := Machine.step e.bounds (e.env (.deterministic o) x false) x.vm
    let answer := Result.values [.i32 dest.2.code]
    (∃ t, Session.Engine.invoked (.deterministic o) host e.base s .step t answer) ∧
    ∀ t r, Session.Engine.invoked (.deterministic o) host e.base s .step t r →
      r = answer ∧ Rep e (fun _ => ()) (fun _ => True) (x.afterLocal dest) t :=
  Proofs.empty_invocation hh hb hw old

theorem exact_empty (hh : host = noHost ∨ HostOk host) (hb : e.bounds.valid) (hw : e.words = []) :
    Session.Exact (basic P e emptyProvider) (Session.Engine.invoked P host e.base)
      (Rep e (fun _ => ()) (fun _ => True)) :=
  exact_basic hh hb (empty_contract P host hw)

end Silmaril.Wasm.Execution.ForthEngine.Single

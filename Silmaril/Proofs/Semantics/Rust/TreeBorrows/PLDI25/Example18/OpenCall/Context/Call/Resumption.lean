module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Source (PrimStep)

theorem installed_of_source_call {program : Program} {name : String} {arg : Source.Result}
    {t s : Sparse.State} {out : Source.Expr}
    (actual : PrimStep (Entry.Scheduled.Head program) (callExpr name arg) t out s []) :
    ∃ fn, program name = some fn ∧ out = fn.apply arg ∧ s = t := by
  obtain ⟨frames, redex, reduct, input, output, head⟩ := actual
  let dummy : Function := ⟨"", .val []⟩
  have reference : Entry.Scheduled.Head (fun _ => some dummy) (callExpr name arg) t (dummy.apply arg) t [] :=
    .inl (.entry (.openCall (.pure (.callPS rfl))))
  obtain ⟨rfl, rfl⟩ := Entry.Scheduled.focus_unique (l := []) head reference input.symm
  apply Callee.call_inv
  refine ⟨[], _, _, rfl, output, ?_⟩
  rcases head with allocation | post
  · unfold callExpr at allocation
    cases allocation with
    | entry entry =>
      cases entry with
      | openCall step => exact .inl step
      | copyBind step => exact .inr (.inr (.copyBind step))
  · exact .inr post

theorem lookup_call_at {target source : Program} {args returns : ResultRel}
    {name : String} {bodyWorld : Source.Result → Source.Result → World}
    (tables : LookupRelAt target source name args returns bodyWorld)
    {fnS : Function} (installed : source name = some fnS)
    {v w : Source.Result} (related : args v w) :
    Closed target source (bodyWorld v w) returns (callExpr name v) (callExpr name w) := by
  obtain ⟨fnT, found, bodies⟩ := tables fnS installed
  intro t s held
  obtain ⟨bodyRank, atBody⟩ := bodies v w related t s held
  have dispatch {program : Program} {fn : Function} (look : program name = some fn)
      (arg : Source.Result) (state : Sparse.State) :
      PrimStep (Entry.Allocation.Head program) (callExpr name arg) state (fn.apply arg) state [] :=
    ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.callPS look)))⟩
  refine ⟨0, fun n => ?_⟩
  cases n with
  | zero => exact held
  | succ n =>
    refine ⟨held, .inr ⟨rfl, ⟨_, t, allocation_step (dispatch found v t)⟩, ?_⟩⟩
    intro out next actual
    cases Entry.Scheduled.primitive_unique (dispatch found v t) actual
    exact ⟨1, bodyRank, _, s, ⟨_, s, allocation_step (dispatch installed w s), rfl, rfl⟩,
      nofun, atBody n⟩

theorem lookup_call {target source : Program} {args returns : ResultRel}
    {bodyWorld : String → Source.Result → Source.Result → World}
    (tables : LookupRel target source args returns bodyWorld)
    {name : String} {fnS : Function} (installed : source name = some fnS)
    {v w : Source.Result} (related : args v w) :
    Closed target source (bodyWorld name v w) returns (callExpr name v) (callExpr name w) :=
  lookup_call_at (tables name) installed related

theorem lookup_call_of_source_ready {target source : Program} {args returns : ResultRel}
    {bodyWorld : String → Source.Result → Source.Result → World}
    (tables : LookupRel target source args returns bodyWorld)
    {name : String} {v w : Source.Result} (related : args v w) {t s : Sparse.State}
    (held : bodyWorld name v w t s)
    (ready : Concurrent.Reducible (Entry.Scheduled.Step source) s (callExpr name w)) :
    AtAll target source (bodyWorld name v w) returns (callExpr name v) t (callExpr name w) s := by
  obtain ⟨_, _, _, physical, _⟩ := ready
  obtain ⟨_, installed, _, _⟩ := installed_of_source_call physical
  exact lookup_call tables installed related t s held

theorem resume_lookup_at {target source : Program} {args returns observe : ResultRel}
    {name : String} {bodyWorld : Source.Result → Source.Result → World} {outer : World}
    (tables : LookupRelAt target source name args returns bodyWorld)
    {fnS : Function} (installed : source name = some fnS)
    {v w : Source.Result} (related : args v w)
    {binder : Option String} {k l : Source.Expr}
    (widen : ∀ {t s}, bodyWorld v w t s → outer t s)
    (resume : ∀ {rt rs t s}, returns rt rs → bodyWorld v w t s →
      AtAll target source outer observe (k.bindResult binder rt) t (l.bindResult binder rs) s)
    {t s : Sparse.State} (held : bodyWorld v w t s) :
    AtAll target source outer observe (.letE binder (callExpr name v) k) t
      (.letE binder (callExpr name w) l) s := by
  obtain ⟨rank, call⟩ := lookup_call_at tables installed related t s held
  exact ⟨rank, fun n => closed_frame_across_at (let_frame_across resume) widen (call n)⟩

theorem resume_lookup {target source : Program} {args returns observe : ResultRel}
    {bodyWorld : String → Source.Result → Source.Result → World} {outer : World}
    (tables : LookupRel target source args returns bodyWorld)
    {name : String} {fnS : Function} (installed : source name = some fnS)
    {v w : Source.Result} (related : args v w)
    {binder : Option String} {k l : Source.Expr}
    (widen : ∀ {t s}, bodyWorld name v w t s → outer t s)
    (resume : ∀ {rt rs t s}, returns rt rs → bodyWorld name v w t s →
      AtAll target source outer observe (k.bindResult binder rt) t (l.bindResult binder rs) s)
    {t s : Sparse.State} (held : bodyWorld name v w t s) :
    AtAll target source outer observe (.letE binder (callExpr name v) k) t
      (.letE binder (callExpr name w) l) s :=
  resume_lookup_at (tables name) installed related widen resume held

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Call

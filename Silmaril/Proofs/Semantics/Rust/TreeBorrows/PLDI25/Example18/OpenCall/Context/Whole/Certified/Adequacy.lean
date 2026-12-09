module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Plans

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified

private theorem body_match {target source : Program} (calls : CallsAtEntry target source) :
    AtAll target source (EmptyMain.BootWorld target source) Eq
      (EmptyMain.body true) Sparse.empty (EmptyMain.body false) Sparse.empty := by
  obtain ⟨rank, tail⟩ := literal_entry_with (target := target) (source := source)
    (fun _ bad => bad.elim) rfl rfl EmptyMain.prepared_initial rfl rfl calls
  exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.prepend_prefix
    allocation_step allocation_step Entry.Scheduled.primitive_unique
    (fun left right => Or.inr ⟨_, _, _, left, right⟩)
    ⟨rank, fun n => Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.widen_match
      Or.inl (tail n)⟩ (EmptyMain.prepare target true) (EmptyMain.prepare source false)

private theorem dispatch {table : Program} {frames : List Source.Frame} {side : Bool}
    (entry : MainLookup table frames side) :
    Source.PrimStep (Entry.Allocation.Head table) EmptyMain.startExpr Sparse.empty
      (Source.fill frames (EmptyMain.body side)) Sparse.empty [] := by
  obtain ⟨fn, found, applied⟩ := entry
  exact ⟨[], _, _, rfl, applied.symm, .entry (.openCall (.pure (.callPS found)))⟩

theorem main_match_with {target source : Program} {k l : List Source.Frame}
    (calls : CallsAtEntry target source) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    AtAll target source (EmptyMain.BootWorld target source) Eq
      EmptyMain.startExpr Sparse.empty EmptyMain.startExpr Sparse.empty := by
  obtain ⟨rank, after⟩ := fill wrappers (body_match calls)
  have world : EmptyMain.BootWorld target source Sparse.empty Sparse.empty :=
    .inr ⟨_, _, _, EmptyMain.prepare target true, EmptyMain.prepare source false⟩
  have edgeT := dispatch mainT
  have edgeS := allocation_step (dispatch mainS)
  refine ⟨rank, fun n => ?_⟩
  cases n with
  | zero => exact world
  | succ n =>
    have step := allocation_step edgeT
    refine ⟨world, .inr ⟨Entry.Scheduled.running_primitive step, ⟨_, _, step⟩, ?_⟩⟩
    intro out next actual
    cases Entry.Scheduled.primitive_unique edgeT actual
    exact ⟨1, rank, _, Sparse.empty, ⟨_, _, edgeS, rfl, rfl⟩, nofun, after n⟩

theorem adequacy_with {target source : Program} {k l : List Source.Frame}
    (calls : CallsAtEntry target source) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    Adequacy target source := by
  have sim := main_match_with calls wrappers mainT mainS
  refine ⟨EmptyMain.singleton_safe sim, ?_⟩
  intro _ _ _ run observed
  obtain ⟨schedule, last, _, trace, result, _, rfl⟩ := EmptyMain.singleton_return sim run observed
  exact ⟨schedule, last, trace, result⟩

theorem adequacy {target source : Program} {k l : List Source.Frame}
    (calls : PureCalls target source Eq) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    Adequacy target source :=
  adequacy_with (fun _ _ => pure_calls calls) wrappers mainT mainS

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified

module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open OpenCall (Program seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External (Site CodeFrame bind_let)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy
open Iris Iris.BI ProofMode

@[expose] def table : Program := fun _ => none
@[expose] def observed : Source.Result := .val [.integer 47]
@[expose] def singleton (thread : Example18.Thread) : Example18.Pool := ⟨[thread], Sparse.empty⟩

@[expose] def poison (tail : Source.Expr) : Source.Expr := seq (.val [.poison]) tail
private def afterFirst := singleton (asThread (poison observed.toExpr))
@[expose] def start := singleton (asThread (poison (poison observed.toExpr)))
@[expose] def finish := singleton (.inr observed)

private theorem at_singleton {thread found : Example18.Thread} {i : Nat}
    (lookup : (singleton thread).threads[i]? = some found) : i = 0 ∧ thread = found := by
  have bound := (List.getElem?_eq_some_iff.mp lookup).1
  have zero : i = 0 := Nat.lt_one_iff.mp bound
  subst i
  exact ⟨rfl, Option.some.inj lookup⟩

private theorem poison_step (tail : Source.Expr) :
    Concurrent.PoolStep (Activation.Step table) (singleton (.inl (poison tail))) 0
      (singleton (asThread tail)) :=
  .run rfl (PhaseScheduler.poison_let_iff.mpr ⟨rfl, rfl⟩)

private theorem poison_step_inv {tail : Source.Expr} {i : Nat} {next : Example18.Pool}
    (actual : Concurrent.PoolStep (Activation.Step table) (singleton (.inl (poison tail))) i next) :
    next = singleton (asThread tail) := by
  cases actual with
  | run found edge =>
    obtain ⟨rfl, same⟩ := at_singleton found
    cases Sum.inl.inj same
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.poison_let_iff.mp edge
    rfl

private theorem finish_safe : Concurrent.PoolSafe (Activation.Step table) finish := by
  intro _ _ run _ _ found
  cases run with
  | refl =>
    obtain ⟨_, impossible⟩ := at_singleton found
    cases impossible
  | cons step _ =>
    cases step with
    | run selected _ =>
      obtain ⟨_, impossible⟩ := at_singleton selected
      cases impossible

private theorem poison_safe {tail : Source.Expr}
    (safe : Concurrent.PoolSafe (Activation.Step table) (singleton (asThread tail))) :
    Concurrent.PoolSafe (Activation.Step table) (singleton (.inl (poison tail))) := by
  intro _ _ reached _ _ found
  cases reached with
  | refl =>
    obtain ⟨_, same⟩ := at_singleton found
    cases Sum.inl.inj same
    exact ⟨_, _, PhaseScheduler.poison_let_iff.mpr ⟨rfl, rfl⟩⟩
  | cons first rest =>
    cases poison_step_inv first
    exact safe rest found

variable {GF : BundledGFunctors}

local bi (IProp GF)

private def post : Assertion GF Unit := fun p => iprop(⌜Returns Eq p.slot p.target p.source⌝)
private def resources : Assertion GF Unit := fun _ => iprop(emp)
private def initial : Position Unit := ⟨(), 0, start, start⟩

variable [TagView.Resource GF]

private def world (name : GName) : Assertion GF Unit :=
  fun _ => TagView.Authority name (∅ : TagView.Table)

private theorem simulate (name : GName) :
    ⊢ Sim (Activation.Step table) (Activation.Step table) (world name) resources post initial := by
  let middle := initial.after initial.phase
    (initial.target.replace initial.slot (asThread (poison observed.toExpr)) initial.target.state) initial.source
  let ending : Position Unit := ⟨(), 0, finish, afterFirst⟩
  let site : Site := ⟨"", none, observed.toExpr, poison observed.toExpr⟩
  let p : Source.Result := .val [.poison]
  have atLet : site.atRhs middle.slot middle.target middle.source p.toExpr p.toExpr := ⟨rfl, rfl⟩
  have frame : CodeFrame (world name) (resources (GF := GF)) := fun _ _ _ => .rfl
  have targetOnly : initial.target.threads[initial.slot]? = some (.inl (poison (poison observed.toExpr))) := rfl
  have transport : Input (Activation.Step table) (world name) resources initial ⊢
      Input (Activation.Step table) (world name) resources middle :=
    .rfl
  have tailReplay : Replay (Activation.Step table) 0 afterFirst finish :=
    replay_single (poison_step observed.toExpr)
  iapply unfold_sim.mpr
  iapply (least_poison (p := initial) targetOnly transport)
  iapply unfold_sim.mp
  iapply (bind_let (p := middle) (target := table) (source := table) (post := post) atLet frame)
  inext
  change (⊢ Sim (Activation.Step table) (Activation.Step table) (world name) resources post ending)
  iapply unfold_sim.mpr
  iapply (least_finish_after (p := ending) (phase := ()) (ready := finish) tailReplay bupd_intro)
  iintro input
  iunfold Input at input
  icases input with ⟨_, world, _⟩
  imodintro
  iframe world
  iunfold post
  ipureintro
  exact ⟨observed, observed, rfl, rfl, rfl⟩

private theorem allocated_input :
    ⊢ |==> ∃ name : GName, Input (Activation.Step table) (world (GF := GF) name) resources initial ∗
      Sim (Activation.Step table) (Activation.Step table) (world name) resources post initial := by
  have empty : ⊢ |==> ∃ name, TagView.Authority (GF := GF) name (∅ : TagView.Table) :=
    ghost_map_alloc_empty
  imod empty with ⟨%name, authority⟩
  imodintro
  iexists name
  isplitl [authority]
  · iunfold Input
    iunfold world
    iframe authority
    isplitr []
    · ipureintro
      have once : Concurrent.PoolSafe (Activation.Step table) afterFirst :=
        poison_safe (tail := observed.toExpr) finish_safe
      exact ⟨poison_safe (tail := poison observed.toExpr) once, rfl, rfl⟩
    · exact .rfl
  · iapply simulate name

/-- From the allocated authority, extract the actual related return.
The simulation takes one target-only selection, one paired selection and
a final source-only binding, on heaps that start at Sparse.empty. -/
theorem allocated_poison_return (GF : BundledGFunctors.{0, 0, 0}) [TagView.Resource GF] :
    ∃ sourceEnd, Replay (Activation.Step table) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr observed) := by
  have targetTrace : Concurrent.PoolSteps (Activation.Step table) start [0, 0] finish :=
    .cons (poison_step (poison observed.toExpr)) (.cons (poison_step observed.toExpr) .refl)
  have outcome := finite_allocated (p := initial) (n := 2) (last := finish)
    (targetStep := Activation.Step table) (sourceStep := Activation.Step table)
    (observe := Returns Eq) (world := world (GF := GF)) (localResources := fun _ => resources)
    (post := fun _ => post) (returns_terminal (Activation.Step table) Eq)
    (fun _ _ => .rfl) targetTrace allocated_input
  have returned : finish.threads[0]? = some (.inr observed) := rfl
  obtain ⟨sourceEnd, vs, trace, found, same⟩ := return_of_outcome (related := Eq) outcome returned
  exact ⟨sourceEnd, trace, same.symm ▸ found⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy

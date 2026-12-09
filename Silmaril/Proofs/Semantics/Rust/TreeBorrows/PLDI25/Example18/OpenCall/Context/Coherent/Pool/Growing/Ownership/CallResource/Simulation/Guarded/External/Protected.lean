module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program ScalarRel seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
open TagView.Mixed (PrivateSeparated)
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

theorem protected_body_write {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {kinds : TagView.Table} {mt ms : HeapView.Map}
    {loc : Location} {tag : Sparse.NumericTag} {oldT oldS : Sparse.Scalar}
    {target source : Program} {valueT valueS : Int} {site : Site}
    {tailT tailS : Source.Expr} {t s : Example18.Pool} {i : Nat}
    (found : site.atRhs i t s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer valueT])) tailT)
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer valueS])) tailS))
    (ensures : CallResource.Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (post : Assertion GF WritePhase) :
    let reservedPhase : WritePhase := ⟨kinds, mt, ms, .reserved, oldT, oldS⟩;
    let activePhase := reservedPhase.activate tag loc valueT valueS;
    let sim := Sim (Activation.Step target) (Activation.Step source)
      (writeWorld names scalar calls) (writerResources names call payload loc tag) post;
    ⊢ (∀ next : Example18.Pool, ∀ back : Example18.Pool,
      ⌜site.atRhs i next back (seq (.val [.poison]) tailT) (seq (.val [.poison]) tailS)⌝ -∗
        ▷ sim ⟨activePhase, i, next, back⟩) -∗ sim ⟨reservedPhase, i, t, s⟩ := by
  intro reservedPhase activePhase sim
  obtain ⟨atT, atS⟩ := found
  dsimp only [sim]
  iintro continuation
  iapply intro_step
  iintro input
  iunfold Input at input
  icases input with ⟨%current, world, owned⟩
  iunfold writeWorld at world
  iunfold writerResources at owned
  icases owned with ⟨call, writer⟩
  imod selected_write_in_let (targetProgram := target) current.1 .refl atT atS
    ensures separateT separateS _ $$ [$world $call $writer $continuation] with ⟨progress, handle⟩
  imodintro
  iunfold Advance
  iunfold Select
  iframe progress
  iintro %next %actual
  imod handle $$ %next %actual with ⟨%back, %matched, world, call, writer, continuation⟩
  have safe : Concurrent.PoolSafe (Activation.Step source) back :=
    replay_safe (replay_single matched.1) current.1
  have found : site.atRhs i next back (seq (.val [.poison]) tailT) (seq (.val [.poison]) tailS) :=
    ⟨matched.2.1.selected, matched.2.2.1.selected⟩
  ihave laterSim := continuation $$ %next %back %found
  imodintro
  iunfold Matched
  iexists activePhase, s, back
  isplitr [world call writer laterSim]
  · ipureintro
    exact ⟨replay_refl, matched.1⟩
  · inext
    dsimp only [Position.after]
    iframe laterSim
    iunfold Input
    iunfold writeWorld
    iunfold writerResources
    dsimp only [activePhase, WritePhase.activate, reservedPhase]
    iframe world call writer
    ipureintro
    exact ⟨safe, by simp [found.1], by simp [found.2]⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

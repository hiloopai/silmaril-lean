module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource (Fragment)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation (init_empty World)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Iris Iris.Algebra Iris.BI Iris.Std.PartialMap
open ProtectorEnd (EndPlan ActivatedExit)

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
local bi (IProp GF)

/-- Allocate the four components once from the actual empty physical states
and the two finite tables used by installed dispatch. -/
theorem init (targetProgram sourceProgram : CallResource.Simulation.Program.Table) (scalar : OpenCall.ScalarRel) :
    ⊢ |==> ∃ names : Names,
      Interp (GF := GF) names targetProgram sourceProgram scalar Maps.empty Sparse.empty Sparse.empty := by
  imod (CallResource.Simulation.Program.init (GF := GF) targetProgram sourceProgram) with ⟨%programs, tables⟩
  imod (init_empty (GF := GF) scalar) with ⟨%borrow, world⟩
  imod (CallResource.Public.init (GF := GF) borrow.calls Sparse.empty Sparse.empty) with ⟨%publicCalls, calls⟩
  imod (Taint.init (GF := GF) Sparse.empty) with ⟨%taint, registry⟩
  imodintro
  iexists ⟨programs, borrow, publicCalls, taint⟩
  simp only [Interp, Maps.empty]
  iframe tables world calls registry

/-- At every actual activated target close, match a physical source close,
consume the registered full empty fragment once, and restore the composite. -/
theorem end_call (names : Names) {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State}
    {c : CallId} {plan : EndPlan} {writer : Block → Int → Option Tag}
    (singleton : maps.calls = CallResource.Simulation.Cleanup.callEntry c ∅)
    (noTargetViews : maps.target = ∅) (noSourceViews : maps.source = ∅)
    (cover : plan.Covers s.blocks c)
    (shape : ∀ b tree, s.blocks b = some tree → ∀ off,
      ActivatedExit (tree.map (Sparse.Item.project off)) s.calls c (writer b off))
    (issuedT : c < t.nextCall) (issuedS : c < s.nextCall) (frame : IProp GF) :
    ⊢ Interp names targetProgram sourceProgram scalar maps t s ∗ CallResource.Public.Token names.publicCalls c ∗ frame ==∗
      ⌜∃ next, SuffixStep t (exit c) (.inl afterExit) next⌝ ∗
      (∀ next : Sparse.State, ∀ out : Thread, ⌜SuffixStep t (exit c) out next⌝ -∗ |==>
        ∃ back : Sparse.State,
          ⌜out = .inl afterExit ∧ SuffixStep s (exit c) (.inl afterExit) back ∧ CallResource.Public.Dead next back c⌝ ∗
          Interp names targetProgram sourceProgram scalar { maps with calls := ∅ } next back ∗
          CallResource.Public.Token names.publicCalls c ∗ frame) := by
  let registry := fun (t s : Sparse.State) =>
    iprop(CallResource.Public.InterpAt (GF := GF) names.publicCalls names.borrow.calls maps.publicCalls t s ∗
    Taint.InterpAt names.taint maps.taint s ∗ CallResource.Public.Token names.publicCalls c ∗ frame)
  let post := fun (t s : Sparse.State) => iprop(registry t s ∗ ⌜CallResource.Public.Dead t s c⌝)
  have release (next back : Sparse.State)
      (actual : SuffixStep t (exit c) (.inl afterExit) next)
      (matched : SuffixStep s (exit c) (.inl afterExit) back) :
      ⊢ registry t s ==∗ Fragment names.borrow.calls c ∅ ∗ post next back := by
    dsimp only [registry, post]
    iintro ⟨calls, taint, #token, frame⟩
    ihave ⟨call, calls, %dead⟩ := CallResource.Public.take_closed actual matched issuedT issuedS $$ calls token
    ihave taint := Taint.transport_at (.close (suffix_step_exit_iff.mp matched) shape) $$ taint
    imodintro
    iframe call calls taint token frame %dead
  iunfold Interp
  rw [singleton, noTargetViews, noSourceViews]
  iintro ⟨⟨#programs, world, calls, taint⟩, #token, frame⟩
  have close := CallResource.Simulation.Cleanup.close_with names.borrow (scalar := scalar) (kinds := maps.tags) cover shape (registry t s) post release
  dsimp only [registry, post, CallResource.Simulation.Cleanup.PublicWorld] at close
  imod close $$ [$world $calls $taint $token $frame] with ⟨%progress, continuation⟩
  imodintro
  isplitr
  · exact pure_intro progress
  iintro %next %out %actual
  imod continuation $$ %next %out %actual with ⟨%back, %edges, world, ⟨calls, taint, #token, frame⟩, %dead⟩
  imodintro
  iexists back
  iframe programs world calls taint token frame
  exact pure_intro ⟨edges.1, edges.2.1, dead⟩

/-- A scalar observed at the public pointer interface carries an exact public
kind and an issued tag in both physical states. The composite is retained. -/
theorem observe_pointer (names : Names) {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State}
    {target : Sparse.Scalar} {loc : Location} {tag : Sparse.NumericTag} :
    ⊢ Interp names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls target (.pointer loc tag) -∗
      Interp names targetProgram sourceProgram scalar maps t s ∗
      ⌜target = .pointer loc tag ∧ get? maps.tags tag = some .publicTag ∧
        tag < t.nextTag ∧ tag < s.nextTag⌝ := by
  iintro ⟨world, value⟩
  ihave ⟨%same, #tag⟩ := PublicScalar.pointer_source $$ value
  iunfold Interp at world
  icases world with ⟨programs, world, registry, taint⟩
  iunfold World at world
  icases world with ⟨%related, calls, views⟩
  iunfold TagView.Mixed.Views at views
  icases views with ⟨%permissions, kinds, target, source⟩
  ihave ⟨%kind, kinds, _⟩ := TagView.lookup $$ [$kinds $tag]
  simp only [Interp, World, TagView.Mixed.Views]
  iframe programs %related calls %permissions kinds target source registry taint
  exact pure_intro ⟨same, kind, permissions.fresh kind⟩

/-- Publish a singleton protected byte using the Iris scalar relation and
retain its physical public-byte assertion in the restored composite. -/
theorem publish_scalar (names : Names) {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {loc : Location}
    {tag : Sparse.NumericTag} {c : CallId} {entries : CallResource.ProtectionMap}
    {t s : Sparse.State} {vt vs : Sparse.Scalar}
    (project : PublicScalar.Observation vt vs → scalar vt vs) (frame : IProp GF) :
    ⊢ Interp names targetProgram sourceProgram scalar
        { maps with
          calls := CallResource.Simulation.Cleanup.callEntry c (CallResource.Simulation.Cleanup.writerPayload tag entries)
          target := CallResource.Simulation.Cleanup.writerView tag loc vt
          source := CallResource.Simulation.Cleanup.writerView tag loc vs } t s ∗
      Fragment names.borrow.calls c (CallResource.Simulation.Cleanup.writerPayload tag entries) ∗
      CallResource.Simulation.Writer names.borrow .active loc tag vt vs ∗
      PublicScalar.Related names.borrow.tags names.publicCalls vt vs ∗ frame ==∗
      Interp names targetProgram sourceProgram scalar
        { maps with
          calls := CallResource.Simulation.Cleanup.callEntry c ∅
          tags := Iris.Std.insert maps.tags tag .publicTag
          target := ∅
          source := ∅ } t s ∗
      Fragment names.borrow.calls c ∅ ∗ TagView.Fragment names.borrow.tags tag .publicTag ∗
      PublicScalar.At names.borrow.tags names.publicCalls t s loc ∗ frame := by
  simp only [Interp]
  iintro ⟨⟨#programs, world, registry, taint⟩, call, writer, #related, frame⟩
  ihave %observe := PublicScalar.observe $$ related
  imod (CallResource.Simulation.Cleanup.publish_observed names.borrow (project observe) frame) $$
    [$world $call $writer $frame] with ⟨world, call, #tag, frame, %lookups⟩
  ihave #address := PublicScalar.at_of_lookup lookups.1 lookups.2 $$ related
  imodintro
  iunfold CallResource.Simulation.Cleanup.PublicWorld at world
  iframe programs world registry taint call tag address frame

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite

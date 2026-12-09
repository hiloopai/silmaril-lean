module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Restore

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite

open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource (Fragment)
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
      Interp (GF := GF) names targetProgram sourceProgram scalar Maps.empty Sparse.empty Sparse.empty :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.init targetProgram sourceProgram scalar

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
          CallResource.Public.Token names.publicCalls c ∗ frame) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.end_call names singleton noTargetViews noSourceViews cover shape issuedT issuedS frame

/-- A scalar observed at the public pointer interface carries an exact public
kind and an issued tag in both physical states. The composite is retained. -/
theorem observe_pointer (names : Names) {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State}
    {target : Sparse.Scalar} {loc : Location} {tag : Sparse.NumericTag} :
    ⊢ Interp names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls target (.pointer loc tag) -∗
      Interp names targetProgram sourceProgram scalar maps t s ∗
      ⌜target = .pointer loc tag ∧ get? maps.tags tag = some .publicTag ∧
        tag < t.nextTag ∧ tag < s.nextTag⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.observe_pointer names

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
      PublicScalar.At names.borrow.tags names.publicCalls t s loc ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.publish_scalar names project frame

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite

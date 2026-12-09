module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Ownership

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup

open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Iris Iris.Algebra Iris.BI Iris.Std.PartialMap
open ProtectorEnd (EndPlan ActivatedExit)

attribute [local instance] lexOrd

/-- The represented singleton writer can only justify privacy at its own
byte, regardless of the physical heap domain. -/
theorem writer_private_at {layout : Sparse.Layout} {kinds : TagView.Table} {owners : CallMap}
    {tag : Sparse.NumericTag} {loc other : Location} {value : Sparse.Scalar}
    (held : (heapletProjection layout kinds (writerView tag loc value)).privateAt owners other) :
    other = loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.writer_private_at held

/-- Empty represented target views cannot support a private location. -/
theorem no_private_empty {layout : Sparse.Layout} {kinds : TagView.Table} {owners : CallMap}
    {loc : Location} : ¬ (heapletProjection layout kinds ∅).privateAt owners loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.no_private_empty

/-- The active view and the selected ensuring-access entry give the
directional private witness used before publication. -/
theorem writer_is_private {layout : Sparse.Layout} {kinds : TagView.Table} {c : CallId} {payload : Payload}
    {tag : Sparse.NumericTag} {loc : Location} {value : Sparse.Scalar}
    (kind : get? kinds tag = some .active) (ensures : Ensures payload tag loc) :
    (heapletProjection layout kinds (writerView tag loc value)).privateAt
      (callProjection layout (callEntry c payload)) loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.writer_is_private kind ensures

/-- The physical free deletes exactly the selected allocation. -/
theorem free_effect {s next : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    (actual : PrefixHead (.free (.place ⟨loc, tag, 1⟩)) s (.val [.poison]) next []) :
    next = freeCell s loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.free_effect actual

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
local bi (IProp GF)

/-- Publish the strong writer while retaining its exact ensuring-access payload,
as in the strong branch of the frozen publication rule. -/
theorem publish_observed_keep (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {loc : Location} {tag : Sparse.NumericTag} {c : CallId} {entries : ProtectionMap}
    {t s : Sparse.State} {vt vs : Sparse.Scalar}
    (agree : scalar vt vs) (frame : IProp GF) :
    ⊢ World names scalar (callEntry c (writerPayload tag entries)) kinds
          (writerView tag loc vt) (writerView tag loc vs) t s ∗
        Fragment names.calls c (writerPayload tag entries) ∗ Writer names .active loc tag vt vs ∗ frame ==∗
      PublicWorld names scalar (callEntry c (writerPayload tag entries)) (Iris.Std.insert kinds tag .publicTag) t s ∗
        Fragment names.calls c (writerPayload tag entries) ∗ TagView.Fragment names.tags tag .publicTag ∗ frame ∗
        ⌜t.heap loc = some vt ∧ s.heap loc = some vs⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.publish_observed_keep names agree frame

/-- Publish the selected byte and expose its exact lookups in both physical heaps. -/
theorem publish_observed (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {loc : Location} {tag : Sparse.NumericTag} {c : CallId} {entries : ProtectionMap}
    {t s : Sparse.State} {vt vs : Sparse.Scalar}
    (agree : scalar vt vs) (frame : IProp GF) :
    ⊢ World names scalar (callEntry c (writerPayload tag entries)) kinds
          (writerView tag loc vt) (writerView tag loc vs) t s ∗
        Fragment names.calls c (writerPayload tag entries) ∗ Writer names .active loc tag vt vs ∗ frame ==∗
      PublicWorld names scalar (callEntry c ∅) (Iris.Std.insert kinds tag .publicTag) t s ∗
        Fragment names.calls c ∅ ∗ TagView.Fragment names.tags tag .publicTag ∗ frame ∗
        ⌜t.heap loc = some vt ∧ s.heap loc = some vs⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.publish_observed names agree frame

/-- Publish equal or related bytes, consuming both full writer views and emptying the call payload. -/
theorem publish (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {loc : Location} {tag : Sparse.NumericTag} {c : CallId} {entries : ProtectionMap}
    {t s : Sparse.State} {vt vs : Sparse.Scalar}
    (agree : scalar vt vs) (frame : IProp GF) :
    ⊢ Simulation.World names scalar (callEntry c (writerPayload tag entries)) kinds
          (writerView tag loc vt) (writerView tag loc vs) t s ∗
        Fragment names.calls c (writerPayload tag entries) ∗ Writer names .active loc tag vt vs ∗ frame ==∗
      PublicWorld names scalar (callEntry c ∅) (Iris.Std.insert kinds tag .publicTag) t s ∗
        Fragment names.calls c ∅ ∗ TagView.Fragment names.tags tag .publicTag ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.publish names agree frame

/-- Pair every actual closing selection and delete the full selected payload from
the same authority. The old permissions are folded before the physical call
is removed. Neither heap nor its freshness counters change. -/
theorem close_payload_with (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop}
    {c : CallId} {payload : Payload} {t s : Sparse.State} {plan : EndPlan} {writer : Block → Int → Option Tag}
    (cover : plan.Covers s.blocks c)
    (shape : ∀ b tree, s.blocks b = some tree → ∀ off,
      ActivatedExit (tree.map (Sparse.Item.project off)) s.calls c (writer b off))
    (frame : IProp GF) (post : Sparse.State → Sparse.State → IProp GF)
    (release : ∀ next back, SuffixStep t (exit c) (.inl afterExit) next →
      SuffixStep s (exit c) (.inl afterExit) back →
      ⊢ frame ==∗ Fragment names.calls c payload ∗ post next back) :
    ⊢ World names scalar (callEntry c payload) kinds ∅ ∅ t s reservedAt ∗ frame ==∗
      ⌜∃ next, SuffixStep t (exit c) (.inl afterExit) next⌝ ∗
      (∀ next : Sparse.State, ∀ out : Thread, ⌜SuffixStep t (exit c) out next⌝ -∗ |==>
        ∃ back : Sparse.State,
          ⌜out = .inl afterExit ∧ SuffixStep s (exit c) (.inl afterExit) back ∧
            c ∉ next.calls ∧ c ∉ back.calls ∧ next.heap = t.heap ∧ back.heap = s.heap⌝ ∗
          PublicWorld names scalar ∅ kinds next back ∗ post next back) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.close_payload_with names cover shape frame post release

/-- At the actual close endpoints, reclaim the full empty fragment from a
linear frame, delete the authority entry, and return the restored frame. -/
theorem close_with (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {c : CallId} {t s : Sparse.State} {plan : EndPlan} {writer : Block → Int → Option Tag}
    (cover : plan.Covers s.blocks c)
    (shape : ∀ b tree, s.blocks b = some tree → ∀ off,
      ActivatedExit (tree.map (Sparse.Item.project off)) s.calls c (writer b off))
    (frame : IProp GF) (post : Sparse.State → Sparse.State → IProp GF)
    (release : ∀ next back, SuffixStep t (exit c) (.inl afterExit) next →
      SuffixStep s (exit c) (.inl afterExit) back →
      ⊢ frame ==∗ Fragment names.calls c ∅ ∗ post next back) :
    ⊢ PublicWorld names scalar (callEntry c ∅) kinds t s ∗ frame ==∗
      ⌜∃ next, SuffixStep t (exit c) (.inl afterExit) next⌝ ∗
      (∀ next : Sparse.State, ∀ out : Thread, ⌜SuffixStep t (exit c) out next⌝ -∗ |==>
        ∃ back : Sparse.State,
          ⌜out = .inl afterExit ∧ SuffixStep s (exit c) (.inl afterExit) back ∧
            c ∉ next.calls ∧ c ∉ back.calls ∧ next.heap = t.heap ∧ back.heap = s.heap⌝ ∗
          PublicWorld names scalar ∅ kinds next back ∗ post next back) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.close_with names cover shape frame post release

/-- Match every actual target close and delete the full empty call fragment with its authority entry. -/
theorem close (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {c : CallId} {t s : Sparse.State} {plan : EndPlan} {writer : Block → Int → Option Tag}
    (cover : plan.Covers s.blocks c)
    (shape : ∀ b tree, s.blocks b = some tree → ∀ off,
      ActivatedExit (tree.map (Sparse.Item.project off)) s.calls c (writer b off))
    (frame : IProp GF) :
    ⊢ PublicWorld names scalar (callEntry c ∅) kinds t s ∗ Fragment names.calls c ∅ ∗ frame ==∗
      ⌜∃ next, SuffixStep t (exit c) (.inl afterExit) next⌝ ∗
      (∀ next : Sparse.State, ∀ out : Thread, ⌜SuffixStep t (exit c) out next⌝ -∗ |==>
        ∃ back : Sparse.State,
          ⌜out = .inl afterExit ∧ SuffixStep s (exit c) (.inl afterExit) back ∧
            c ∉ next.calls ∧ c ∉ back.calls ∧ next.heap = t.heap ∧ back.heap = s.heap⌝ ∗
          PublicWorld names scalar ∅ kinds next back ∗ frame) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.close names cover shape frame

/-- Restore the public world after the physical frees with no private heaplets left. -/
theorem free_public (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {t s next back : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    (target : PrefixHead (.free (.place ⟨loc, tag, 1⟩)) t (.val [.poison]) next [])
    (source : PrefixHead (.free (.place ⟨loc, tag, 1⟩)) s (.val [.poison]) back [])
    (frame : IProp GF) :
    ⊢ PublicWorld names scalar ∅ kinds t s ∗ TagView.Fragment names.tags tag .publicTag ∗ frame -∗
      PublicWorld names scalar ∅ kinds next back ∗ TagView.Fragment names.tags tag .publicTag ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.free_public names target source frame

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup

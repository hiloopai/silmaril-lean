module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy

import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Directional

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation (World heapletProjection callProjection)
open Iris Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

/-- The physical read leaves the entire block map unchanged when each entry
in the selected range already records its post-read permission. -/
theorem read_blocks {p : Sparse.Place} {blocks : Sparse.Blocks} {calls : List CallId}
    {tree : Sparse.Tree} (found : blocks p.location.1 = some tree)
    (present : (tree.map Sparse.Item.info).any (fun info => info.tag == p.tag) = true)
    (stable : Materialized p calls tree) :
    blocks.read calls p = some blocks :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_blocks found present stable

variable {GF : BundledGFunctors} [TagView.Resource GF] [CallResource.Public.Resource GF]
local bi (IProp GF)

variable [CallResource.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [Taint.Resource GF]

/-- Match a successful positive-size public copy. Agreement is required
only on the selected borrow tree. The directional world supplies call-set
agreement. The physical accesses and the public heap supply separate
permission and value witnesses. -/
theorem match_copy (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p : Sparse.Place} {tree : Sparse.Tree} {vt : Sparse.Value}
    (positive : p.size ≠ 0) (found : t.blocks p.location.1 = some tree)
    (common : s.blocks p.location.1 = some tree)
    (stable : Materialized p t.calls tree) (publicAt : PublicRange maps s p)
    (actual : t.copy p = some (vt, next)) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗ frame -∗
      ∃ vs : Sparse.Value,
        ⌜s.copy p = some (vs, s) ∧ next = t⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next s ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_copy names positive found common stable publicAt actual frame

/-- Match any actual primitive successor of the literal public copy in
runtimes bounded by the source rules. The step returns in place and there
are no spawned threads. -/
theorem match_primitive (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p : Sparse.Place} {tree : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (positive : p.size ≠ 0) (found : t.blocks p.location.1 = some tree)
    (common : s.blocks p.location.1 = some tree)
    (stable : Materialized p t.calls tree) (publicAt : PublicRange maps s p)
    (actual : Source.PrimStep ht (.copy (.place p)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value,
        ⌜out = .val vt ∧ spawned = [] ∧ next = t ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) s []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next s ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_primitive names boundT boundS positive found common stable publicAt actual frame

/-- Open the public pointer relation to align the physical place before matching. -/
theorem match_pointer (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {tree : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0) (found : t.blocks p.location.1 = some tree)
    (common : s.blocks p.location.1 = some tree)
    (stable : Materialized p t.calls tree) (publicAt : PublicRange maps s p)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value,
        ⌜out = .val vt ∧ spawned = [] ∧ next = t ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) s []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next s ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_pointer names boundT boundS size positive found common stable publicAt actual frame

/-- Transfer a successful source borrow read through the directional tree
relation on the admitted explicit entries. Both complete block maps are framed. -/
theorem read_transfer {p : Sparse.Place} {sc tc : List CallId} {sb tb sb' : Sparse.Blocks}
    {st tt : Sparse.Tree} (callEq : sc = tc)
    (sourceAt : sb p.location.1 = some st) (targetAt : tb p.location.1 = some tt)
    (related : ProtectedWrite.SparseTreeEqual sc .forwards st tt)
    (sourceStable : Materialized p sc st) (entries : ReadEntries p sc st tt)
    (sourceRead : sb.read sc p = some sb') :
    sb' = sb ∧ tb.read tc p = some tb :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_transfer callEq sourceAt targetAt related sourceStable entries sourceRead

/-- Match an actual positive-size target copy using source reducibility at
the copy redex, directional stable read transfer, and the Iris public heap. -/
theorem match_directional (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : ReadEntries p s.calls st tt)
    (publicAt : PublicRange maps s p)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ next = t ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_directional names boundT boundS size positive sourceAt targetAt sourceStable entries publicAt safe actual frame

/-- Transfer a successful materialized source read and derive the directional
relation after the physical target read. The read-mode entries also admit foreign
Reserved conflict. -/
theorem read_freezing_transfer {p : Sparse.Place} {allowConflict : Bool} {sc tc : List CallId} {sb tb sb' : Sparse.Blocks}
    {st tt : Sparse.Tree} (callEq : sc = tc)
    (sourceAt : sb p.location.1 = some st) (targetAt : tb p.location.1 = some tt)
    (related : ProtectedWrite.SparseTreeEqual sc .forwards st tt)
    (sourceStable : Materialized p sc st) (entries : UpdatingEntries p sc st tt allowConflict)
    (sourceRead : sb.read sc p = some sb') :
    sb' = sb ∧ ∃ updated : Sparse.Tree,
      tb.read tc p = some (replaceBlock tb p.location.1 updated) ∧
      ProtectorEnd.BlockEqual sc (some st) (some updated) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_freezing_transfer callEq sourceAt targetAt related sourceStable entries sourceRead

/-- Restore the Iris composite after the actual target successor, allowing a
foreign read to freeze target entries. The interpreted control footprint
is disjoint from the changed allocation. -/
theorem match_freezing (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt)
    (publicAt : PublicRange maps s p) (disjoint : ReadFrame maps p.location.1)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_freezing names boundT boundS size positive sourceAt targetAt sourceStable entries publicAt disjoint safe actual frame

/-- A successful read maps items while preserving metadata and the effective
entry at each address outside the accessed range. -/
theorem read_outside {blocks next : Sparse.Blocks} {calls : List CallId} {p : Sparse.Place}
    {loc : Location} (read : blocks.read calls p = some next) (outside : loc ∉ p.locations) :
    ∃ f : Sparse.Item → Sparse.Item,
      next loc.1 = (blocks loc.1).map (List.map f) ∧
        (∀ item, (f item).info = item.info) ∧
        (∀ item, (f item).effective loc.2 = item.effective loc.2) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_outside read outside

/-- Preserve strong call entries at all physically untouched offsets. -/
theorem read_calls_outside {maps : Maps} {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    (frame : ReadRangeFrame maps p) (read : t.blocks.read t.calls p = some blocks)
    (old : CallResource.Interprets maps.calls t) :
    CallResource.Interprets maps.calls { t with blocks } :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_calls_outside frame read old

/-- Preserve represented tag control at all physically untouched offsets. -/
theorem read_views_outside {maps : Maps} {t s : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    (frame : ReadRangeFrame maps p) (read : t.blocks.read t.calls p = some blocks)
    (old : TagView.Mixed.Interpretation maps.tags maps.target maps.source t s) :
    TagView.Mixed.Interpretation maps.tags maps.target maps.source { t with blocks } s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_views_outside frame read old

/-- Match a freezing read with represented control outside the byte range,
including control at other offsets of the selected allocation. -/
theorem match_freezing_range (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt)
    (publicAt : PublicRange maps s p) (disjoint : ReadRangeFrame maps p)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_freezing_range names boundT boundS size positive sourceAt targetAt sourceStable entries publicAt disjoint safe actual frame

/-- Transport public control at a read byte from the successful physical
entry updates and local Active-implies-initialized facts. -/
theorem read_public_inside {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (read : t.blocks.read t.calls p = some blocks) (inside : loc ∈ p.locations)
    (wf : ∀ tree, t.blocks loc.1 = some tree → ∀ item ∈ tree, (item.effective loc.2).WellFormed)
    (old : TagView.PublicControl t loc tag value) :
    TagView.PublicControl { t with blocks } loc tag value :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_public_inside read inside wf old

/-- Successful reads preserve the represented strong protector, including
at read offsets, where the physical access guard establishes liveness. -/
theorem read_protector {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    {loc : Location} {tag : Sparse.NumericTag} {c : CallId}
    (read : t.blocks.read t.calls p = some blocks) (old : CallResource.ProtectedAt t c tag loc) :
    CallResource.ProtectedAt { t with blocks } c tag loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_protector read old

/-- Restore the call interpretation from the physical read without a
range restriction on its represented strong entries. -/
theorem read_calls {maps : Maps} {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    (read : t.blocks.read t.calls p = some blocks) (old : CallResource.Interprets maps.calls t) :
    CallResource.Interprets maps.calls { t with blocks } :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_calls read old

/-- Restore mixed tag control outside the read and public control inside. -/
theorem read_views {maps : Maps} {t s : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    (control : ReadPublicControl maps t p) (read : t.blocks.read t.calls p = some blocks)
    (old : TagView.Mixed.Interpretation maps.tags maps.target maps.source t s) :
    TagView.Mixed.Interpretation maps.tags maps.target maps.source { t with blocks } s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_views control read old

/-- Match a physical freezing copy while preserving public control at read
offsets and strong ensuring-access control throughout the allocation. -/
theorem match_freezing_control (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt)
    (publicAt : PublicRange maps s p) (control : ReadPublicControl maps t p)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_freezing_control names boundT boundS size positive sourceAt targetAt sourceStable entries publicAt control safe actual frame

/-- A successful public-tag read excludes overlapping represented local
and protected Active views. -/
theorem public_read_excludes_private_kinds {reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop}
    {maps : Maps} {t : Sparse.State} {p : Sparse.Place}
    {next : Sparse.Blocks} {selected : Sparse.Tree} {loc : Location}
    {tag : Sparse.NumericTag} {kind : TagView.Kind} {value : Sparse.Scalar}
    (targetAt : t.blocks p.location.1 = some selected)
    (children : ∀ item ∈ selected, ProtectedWrite.HasImmediateChildren (selected.map (·.info.path)) item.info.path)
    (read : t.blocks.read t.calls p = some next) (publicTag : get? maps.tags p.tag = some .publicTag)
    (views : TagView.Mixed.Projects maps.tags maps.target t reservedAt)
    (inside : loc ∈ p.locations) (kindAt : get? maps.tags tag = some kind)
    (byteAt : TagView.viewByte maps.target tag loc = some value) :
    kind ≠ .localTag ∧ kind ≠ .active :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.public_read_excludes_private_kinds targetAt children read publicTag views inside kindAt byteAt

/-- Obtain the old public heap classification from physical access and
pre-read ownership. -/
theorem public_range_of_read {reservedAt : Sparse.State → Location → Sparse.NumericTag → Sparse.Scalar → Prop}
    {maps : Maps} {t s : Sparse.State} {p : Sparse.Place}
    {selected : Sparse.Tree} {next : Sparse.Blocks}
    (targetAt : t.blocks p.location.1 = some selected)
    (children : ∀ item ∈ selected, ProtectedWrite.HasImmediateChildren (selected.map (·.info.path)) item.info.path)
    (read : t.blocks.read t.calls p = some next) (publicTag : get? maps.tags p.tag = some .publicTag)
    (views : TagView.Mixed.Projects maps.tags maps.target t reservedAt) : PublicRange maps s p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.public_range_of_read targetAt children read publicTag views

/-- Match a freezing copy and derive its public range using the authoritative
public kind, actual target access, and pre-read view control. -/
theorem match_freezing_public (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt)
    (children : ∀ item ∈ tt, ProtectedWrite.HasImmediateChildren (tt.map (·.info.path)) item.info.path)
    (support : ReadViewSupport maps t p)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_freezing_public names boundT boundS size positive sourceAt targetAt sourceStable entries children support safe actual frame

/-- The activation-ready Reserved view entails the frozen live Reserved read slice. -/
theorem read_reserved_of_strict {t : Sparse.State} {loc : Location}
    {tag : Sparse.NumericTag} {value : Sparse.Scalar} (old : TagView.Mixed.ReservedControl t loc tag value) :
    ReadReservedControl t loc tag value :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_reserved_of_strict
    old

/-- Restore the live Reserved read slice at the actual touched-offset successor. -/
theorem read_reserved_inside {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (read : t.blocks.read t.calls p = some blocks) (inside : loc ∈ p.locations)
    (wf : Source.StateWF t) (old : ReadReservedControl t loc tag value) :
    ReadReservedControl { t with blocks } loc tag value :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_reserved_inside
    read inside wf old

/-- A physical read through a distinct tag conflicts a represented unconflicted reservation. -/
theorem read_distinct_conflicts_reserved {t : Sparse.State} {blocks : Sparse.Blocks} {p : Sparse.Place}
    {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (read : t.blocks.read t.calls p = some blocks) (inside : loc ∈ p.locations)
    (different : tag ≠ p.tag) (wf : Source.StateWF t)
    (old : TagView.Mixed.ReservedControl t loc tag value) :
    (∃ tree writer, blocks loc.1 = some tree ∧
      tree.find? (fun item => item.info.tag == tag) = some writer ∧
      writer.effective loc.2 = ⟨.initialized, .reserved true⟩) ∧
    ¬ TagView.Mixed.ReservedControl { t with blocks } loc tag value :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_distinct_conflicts_reserved
    read inside different wf old

/-- The existing stable-source directional fragment rules out that conflict transition. -/
theorem updating_read_excludes_reserved {t : Sparse.State} {p : Sparse.Place} {next : Sparse.Blocks}
    {st tt : Sparse.Tree} {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (targetAt : t.blocks p.location.1 = some tt)
    (related : ProtectedWrite.SparseTreeEqual t.calls .forwards st tt)
    (sourceStable : Materialized p t.calls st) (entries : UpdatingEntries p t.calls st tt)
    (read : t.blocks.read t.calls p = some next) (inside : loc ∈ p.locations)
    (different : tag ≠ p.tag) (wf : Source.StateWF t)
    (old : TagView.Mixed.ReservedControl t loc tag value) : False :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.updating_read_excludes_reserved
    targetAt related sourceStable entries read inside different wf old

/-- Match a public freezing copy and return both physical state well-formedness
witnesses. Target input WF supplies lazy-permission initialization for represented
views and realized ancestry for private-range exclusion. The admitted
read entries rule out overlap with an unconflicted Reserved view. -/
theorem match_freezing_public_wf (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt)
    (targetWF : Source.StateWF t) (sourceWF : Source.StateWF s)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back [] ∧
          Source.StateWF next ∧ Source.StateWF back⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_freezing_public_wf
    names boundT boundS size positive sourceAt targetAt sourceStable entries
    targetWF sourceWF safe actual frame

/-- Restore the physical view interpretation in read mode. The source
is fixed, and target Reserved views may intersect the actual read. -/
theorem read_live_views {maps : Maps} {t s : Sparse.State} {p : Sparse.Place}
    {tree : Sparse.Tree} {blocks : Sparse.Blocks}
    (targetAt : t.blocks p.location.1 = some tree) (wf : Source.StateWF t)
    (read : t.blocks.read t.calls p = some blocks) (publicTag : get? maps.tags p.tag = some .publicTag)
    (old : TagView.Mixed.Interpretation maps.tags maps.target maps.source t s ReadReservedControl) :
    TagView.Mixed.Interpretation maps.tags maps.target maps.source { t with blocks } s ReadReservedControl :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_live_views targetAt wf read publicTag old

/-- The live Reserved arm is forward-related before the read, and
the common foreign read leaves both initialized entries conflicted. -/
theorem reserved_conflict_entry {calls : List CallId} {left right : Tree} {tag : Tag}
    {protector : Option Protector} {rel : Relation}
    (foreign : rel.isLocal = false) (live : protectorActive calls protector = true) :
    ProtectedWrite.PermEqUpTo calls left right tag protector .forwards
      ⟨.initialized, .reserved true⟩ ⟨.initialized, .reserved false⟩ ∧
    applyAccessPerm .read rel (protectorActive calls protector) ⟨.initialized, .reserved true⟩ =
      some ⟨.initialized, .reserved true⟩ ∧
    applyAccessPerm .read rel (protectorActive calls protector) ⟨.initialized, .reserved false⟩ =
      some ⟨.initialized, .reserved true⟩ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.reserved_conflict_entry foreign live

/-- Match a public copy in the read interpretation, including the live
Reserved conflict arm. Both physical successors are well formed. -/
theorem match_public_read_wf (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {st tt : Sparse.Tree} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (positive : p.size ≠ 0)
    (sourceAt : s.blocks p.location.1 = some st) (targetAt : t.blocks p.location.1 = some tt)
    (sourceStable : Materialized p s.calls st) (entries : UpdatingEntries p s.calls st tt true)
    (targetWF : Source.StateWF t) (sourceWF : Source.StateWF s)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithReadPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧ back = s ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back [] ∧
          Source.StateWF next ∧ Source.StateWF back⌝ ∗
        WithReadPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_public_read_wf
    names boundT boundS size positive sourceAt targetAt sourceStable entries targetWF sourceWF safe actual frame

/-- Every admitted permission relation survives two successful reads at the same tag and protector. -/
theorem read_permission_relation {calls : List CallId} {via tag : Tag} {prot : Option Protector}
    {direction : ProtectedWrite.Direction} {left right nextLeft nextRight : Tree} {a b newA newB : LazyPermission}
    (related : ProtectedWrite.PermEqUpTo calls left right tag prot direction a b)
    (stepL : left.mapM (fun node => node.applyAccess calls via .read) = some nextLeft)
    (stepR : right.mapM (fun node => node.applyAccess calls via .read) = some nextRight)
    (readL : applyAccessPerm .read (accessRelation tag via) (protectorActive calls prot) a = some newA)
    (readR : applyAccessPerm .read (accessRelation tag via) (protectorActive calls prot) b = some newB) :
    ProtectedWrite.PermEqUpTo calls nextLeft nextRight tag prot direction newA newB :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_permission_relation
    related stepL stepR readL readR

/-- Actual list reads preserve the directional relation on a projected tree. -/
theorem read_tree_relation {calls : List CallId} {via : Tag} {direction : ProtectedWrite.Direction}
    {left right nextLeft nextRight : Tree}
    (related : ProtectedWrite.TreeEqual calls direction left right)
    (stepL : left.mapM (fun node => node.applyAccess calls via .read) = some nextLeft)
    (stepR : right.mapM (fun node => node.applyAccess calls via .read) = some nextRight) :
    ProtectedWrite.TreeEqual calls direction nextLeft nextRight :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_tree_relation
    related stepL stepR

/-- Successful Sparse range updates preserve the selected directional trees at every offset. -/
theorem read_range_preserves_relation {p : Sparse.Place} {calls : List CallId}
    {direction : ProtectedWrite.Direction} {source target nextS nextT : Sparse.Blocks}
    {st tt : Sparse.Tree} (sourceAt : source p.location.1 = some st) (targetAt : target p.location.1 = some tt)
    (related : ProtectedWrite.SparseTreeEqual calls direction st tt)
    (sourceRead : source.read calls p = some nextS) (targetRead : target.read calls p = some nextT) :
    ∃ st' tt', nextS = replaceBlock source p.location.1 st' ∧ nextT = replaceBlock target p.location.1 tt' ∧
      ProtectedWrite.SparseTreeEqual calls direction st' tt' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_range_preserves_relation
    sourceAt targetAt related sourceRead targetRead

/-- Both physical read updates preserve the forward relation of the whole block map. -/
theorem read_blocks_preserve_relation {p : Sparse.Place} {calls : List CallId}
    {source target nextS nextT : Sparse.Blocks}
    (related : ProtectorEnd.BlocksEqual calls source target)
    (sourceRead : source.read calls p = some nextS) (targetRead : target.read calls p = some nextT) :
    ProtectorEnd.BlocksEqual calls nextS nextT :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_blocks_preserve_relation
    related sourceRead targetRead

/-- Match a public copy from independent source reducibility and an actual target step.
The source and target worlds are restored at their actual successors. -/
theorem match_public_read_preserved_wf (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State}
    {p q : Sparse.Place} {out : Source.Expr} {spawned : List Source.Expr}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size)
    (targetWF : Source.StateWF t) (sourceWF : Source.StateWF s)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (actual : Source.PrimStep ht (.copy (.place q)) t out next spawned) (frame : IProp GF) :
    ⊢ WithReadPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Sparse.State,
        ⌜out = .val vt ∧ spawned = [] ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back [] ∧
          Source.StateWF next ∧ Source.StateWF back⌝ ∗
        WithReadPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_public_read_preserved_wf
    names boundT boundS size targetWF sourceWF safe actual frame

/-- A successful source projection read justifies the target permission check.
The ancestor premises are used on the target in the Disabled-in-practice case. -/
theorem read_permission_exists {calls : List CallId} {via tag : Tag} {prot : Option Protector}
    {direction : ProtectedWrite.Direction} {left right nextLeft : Tree} {a b newA : LazyPermission}
    (related : ProtectedWrite.PermEqUpTo calls left right tag prot direction a b)
    (stepL : left.mapM (fun node => node.applyAccess calls via .read) = some nextLeft)
    (readL : applyAccessPerm .read (accessRelation tag via) (protectorActive calls prot) a = some newA)
    (parents : ∀ parent ∈ right, parent.tag <+: tag → b.init = .initialized →
      parent.perm.init = .initialized ∧
        (protectorActive calls prot = true → parent.perm.permission ≠ .disabled)) :
    ∃ newB, applyAccessPerm .read (accessRelation tag via) (protectorActive calls prot) b = some newB :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_permission_exists
    related stepL readL parents

/-- Successful source list access transfers to the related target at the same path. -/
theorem read_tree_exists {calls : List CallId} {via : Tag} {direction : ProtectedWrite.Direction}
    {left right nextLeft : Tree}
    (related : ProtectedWrite.TreeEqual calls direction left right)
    (stepL : left.mapM (fun node => node.applyAccess calls via .read) = some nextLeft)
    (parents : ∀ parent ∈ right, ∀ item ∈ right, parent.tag <+: item.tag → item.perm.init = .initialized →
      parent.perm.init = .initialized ∧
        (protectorActive calls item.protector = true → parent.perm.permission ≠ .disabled)) :
    ∃ nextRight, right.mapM (fun node => node.applyAccess calls via .read) = some nextRight :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_tree_exists
    related stepL parents

/-- Actual Sparse source success transfers to the selected target allocation. -/
theorem read_range_exists {p : Sparse.Place} {calls : List CallId} {direction : ProtectedWrite.Direction}
    {source nextS : Sparse.Blocks} {t : Sparse.State} {st tt : Sparse.Tree}
    (commonCalls : calls = t.calls) (sourceAt : source p.location.1 = some st)
    (targetAt : t.blocks p.location.1 = some tt) (targetWF : Source.StateWF t)
    (related : ProtectedWrite.SparseTreeEqual calls direction st tt)
    (sourceRead : source.read calls p = some nextS) :
    ∃ nextT, t.blocks.read t.calls p = some nextT :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.read_range_exists
    commonCalls sourceAt targetAt targetWF related sourceRead

/-- Physical source copy success gives target copy success through related trees and heap domains. -/
theorem copy_exists {scalar : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s back : Sparse.State} {p : Sparse.Place} {values : Sparse.Value}
    (related : StateRel scalar view owners t s) (targetWF : Source.StateWF t)
    (sourceCopy : s.copy p = some (values, back)) :
    ∃ vt next, t.copy p = some (vt, next) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.copy_exists
    related targetWF sourceCopy

/-- Derive a target public copy from source reducibility while retaining the pre-world and frame. -/
theorem public_copy_reducible (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State} {p q : Sparse.Place}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (targetWF : Source.StateWF t)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (frame : IProp GF) :
    ⊢ WithReadPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ next : Sparse.State,
        ⌜Source.PrimStep ht (.copy (.place q)) t (.val vt) next []⌝ ∗
        WithReadPublicHeap names targetProgram sourceProgram scalar maps t s ∗
        PublicScalar.Related names.borrow.tags names.publicCalls
          (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.public_copy_reducible
    names boundT boundS size targetWF safe frame

/-- Derive the target step and match both public copies at their actual successors. -/
theorem match_public_read_from_source (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State} {p q : Sparse.Place}
    {ht hs : Source.HeadRelation} (boundT : Source.HeadBounds ht) (boundS : Source.HeadBounds hs)
    (size : q.size = p.size) (targetWF : Source.StateWF t) (sourceWF : Source.StateWF s)
    (safe : ∃ result after children, Source.PrimStep hs (.copy (.place p)) s result after children)
    (frame : IProp GF) :
    ⊢ WithReadPublicHeap names targetProgram sourceProgram scalar maps t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ next : Sparse.State, ∃ back : Sparse.State,
        ⌜Source.PrimStep ht (.copy (.place q)) t (.val vt) next [] ∧
          Source.PrimStep hs (.copy (.place p)) s (.val vs) back [] ∧
          Source.StateWF next ∧ Source.StateWF back⌝ ∗
        WithReadPublicHeap names targetProgram sourceProgram scalar maps next back ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.match_public_read_from_source
    names boundT boundS size targetWF sourceWF safe frame

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy

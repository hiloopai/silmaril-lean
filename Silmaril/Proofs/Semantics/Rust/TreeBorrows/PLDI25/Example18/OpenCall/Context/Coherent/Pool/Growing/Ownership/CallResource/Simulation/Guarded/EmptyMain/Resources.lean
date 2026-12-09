module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry (retagRoot reservedChild)
open Example18.Entry.Allocation (root withCell)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
open Iris Iris.Algebra Iris.BI Iris.Std.PartialMap
open ProtectorEnd (BlockEqual BlocksEqual)

attribute [local instance] lexOrd

private abbrev child : Sparse.Item := reservedChild [rootTag] writerTag protector address.2
private abbrev tree : Sparse.Tree := [root rootTag, child]

private theorem protected_blocks (block : Block) :
    protectedState.blocks block = if block = address.1 then some tree else none := by
  by_cases atBlock : block = address.1 <;>
    simp [protectedState, retagRoot, opened, Entry.initCall, allocated, withCell, replaceBlock,
      atBlock, Sparse.empty]

private theorem blocks_related : BlocksEqual protectedState.calls protectedState.blocks protectedState.blocks := by
  intro block
  rw [protected_blocks]
  split
  · intro offset
    refine ⟨rfl, ?_⟩
    intro left inLeft right inRight path
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at inLeft inRight
    rcases inLeft with rfl | rfl <;> rcases inRight with rfl | rfl
    all_goals first | exact ⟨rfl, .refl _⟩ | cases path
  · trivial

private theorem call_key {c : CallId} {p : CallResource.Payload}
    (found : get? calls c = some p) : c = protector ∧ p = payload := by
  by_cases same : c = protector
  · subst c
    exact ⟨rfl, (Option.some.inj (show some payload = some p from found)).symm⟩
  · simp [calls, openCalls, Iris.Std.LawfulPartialMap.get?_insert, Ne.symm same,
      Iris.Std.get?_empty] at found

private theorem kind_key {tag : Sparse.NumericTag} {kind : TagView.Kind}
    (found : get? protectedTags tag = some kind) :
    tag = writerTag ∧ kind = .reserved ∨ tag = rootTag ∧ kind = .publicTag := by
  by_cases writer : tag = writerTag
  · subst tag
    exact .inl ⟨rfl, (Option.some.inj (show some .reserved = some kind from found)).symm⟩
  · by_cases publicRoot : tag = rootTag
    · subst tag
      exact .inr ⟨rfl, (Option.some.inj (show some .publicTag = some kind from found)).symm⟩
    · simp [protectedTags, publicTags, Iris.Std.LawfulPartialMap.get?_insert, Ne.symm writer,
        Ne.symm publicRoot, Iris.Std.get?_empty] at found

private theorem view_key {tag : Sparse.NumericTag} {block : Block} {bytes : HeapView.Contents}
    (found : get? views (tag, block) = some bytes) :
    tag = writerTag ∧ block = address.1 ∧ bytes = TagView.Mixed.byteAt address.2 .poison := by
  by_cases same : (writerTag, address.1) = (tag, block)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨rfl, rfl, (Option.some.inj (show some _ = some bytes from found)).symm⟩
  · simp [views, TagView.Mixed.writeByte, Iris.Std.LawfulPartialMap.get?_insert, same,
      Iris.Std.get?_empty] at found

private theorem control : TagView.Mixed.ReservedControl protectedState address writerTag .poison := by
  refine ⟨rfl, tree, child, rfl, rfl, rfl, ?_⟩
  intro item member
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

theorem protected_runtime : CallResource.ProtectedAt protectedState protector writerTag address := by
  refine ⟨by decide, by decide, tree, child, rfl, rfl, rfl, ?_⟩
  intro _ denied
  cases denied

theorem ensures : CallResource.Ensures payload writerTag address :=
  ⟨Iris.Std.insert ∅ address (.ensuringAccess .strongly), rfl, rfl⟩

theorem interprets : CallResource.Interprets calls protectedState := by
  constructor
  · intro c p lookup
    obtain ⟨rfl, rfl⟩ := call_key lookup
    decide
  · intro c p tag entries lookup atTag
    obtain ⟨rfl, rfl⟩ := call_key lookup
    by_cases known : tag = writerTag
    · subst tag
      decide
    · simp [payload, addEnsuringAccess, Iris.Std.LawfulPartialMap.get?_insert, Ne.symm known, Iris.Std.get?_empty] at atTag
  · intro c p tag entries loc kind lookup atTag atLoc
    obtain ⟨rfl, rfl⟩ := call_key lookup
    by_cases known : tag = writerTag
    · subst tag
      cases (Option.some.inj (show some (Iris.Std.insert ∅ address (.ensuringAccess .strongly)) = some entries from atTag)).symm
      by_cases here : loc = address
      · subst loc
        cases (Option.some.inj (show some (.ensuringAccess .strongly) = some kind from atLoc)).symm
        exact ⟨rfl, protected_runtime⟩
      · simp [Iris.Std.LawfulPartialMap.get?_insert, Ne.symm here, Iris.Std.get?_empty] at atLoc
    · simp [payload, addEnsuringAccess, Iris.Std.LawfulPartialMap.get?_insert, Ne.symm known, Iris.Std.get?_empty] at atTag
  · intro c d p q tag xs ys first second _ _
    exact (call_key first).1.trans (call_key second).1.symm

theorem interpretation : TagView.Mixed.Interpretation protectedTags views views
    protectedState protectedState := by
  have projects : TagView.Mixed.Projects protectedTags views protectedState := by
    constructor
    · intro tag block bytes found
      obtain ⟨rfl, _, _⟩ := view_key found
      exact ⟨.reserved, rfl, fun impossible => by cases impossible⟩
    · intro tag first second xs ys lookup₁ lookup₂
      exact (view_key lookup₁).2.1.trans (view_key lookup₂).2.1.symm
    · intro tag loc value kind found byte
      rcases loc with ⟨block, offset⟩
      unfold TagView.viewByte at byte
      cases h : get? views (tag, block) with
      | none => simp [h] at byte
      | some offsets =>
        obtain ⟨rfl, rfl, rfl⟩ := view_key h
        cases (Option.some.inj (show some .reserved = some kind from found)).symm
        by_cases here : offset = address.2
        · subst offset
          rw [h] at byte
          cases (Option.some.inj (show some .poison = some value from byte)).symm
          exact control
        · rw [h] at byte
          simp [TagView.Mixed.byteAt, Iris.Std.LawfulPartialMap.get?_insert, Ne.symm here,
            Iris.Std.get?_empty] at byte
  refine ⟨?_, projects, projects, fun _ _ => rfl⟩
  intro tag kind found
  rcases kind_key found with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

theorem separate : TagView.Mixed.PrivateSeparated protectedTags views writerTag address.1 := by
  intro other bytes apart found
  exact False.elim (apart (view_key found).1)

private theorem projection_key {c : CallId} {entries : List (Tag × Location)}
    (found : callProjection protectedState.blocks.layout calls c = some entries) : c = protector := by
  unfold callProjection at found
  cases lookup : get? calls c with
  | none => simp [lookup] at found
  | some payload => exact (call_key lookup).1

theorem related :
    StateRel Eq (heapletProjection protectedState.blocks.layout protectedTags views)
      (callProjection protectedState.blocks.layout calls) protectedState protectedState := by
  refine ⟨fun _ => rfl, blocks_related, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro loc _
    exact .inl (fun value found => ⟨value, found, rfl⟩)
  · intro c entries found
    rw [projection_key found]
    decide
  · intro c d first second tag loc other found₁ found₂ _ _
    exact (projection_key found₁).trans (projection_key found₂).symm

section Iris

variable {GF : BundledGFunctors.{0, 0, 0}} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
local bi (IProp GF)

omit [CallResource.Resource GF] [HeapView.Resource GF] in
/-- The public allocation inserts just the fresh tag, leaving heap views alone. -/
theorem own_allocation {name : GName} {tags : TagView.Table} {tag : Sparse.NumericTag}
    (fresh : get? tags tag = none) (frame : IProp GF) :
    ⊢ TagView.Authority name tags ∗ frame ==∗
      TagView.Authority name (Iris.Std.insert tags tag .publicTag) ∗
        TagView.Fragment name tag .publicTag ∗ frame :=
  TagView.insert fresh frame

omit [TagView.Resource GF] [HeapView.Resource GF] in
/-- Install a fresh full call token after a physical call opening. -/
theorem own_open_call {name : GName} {table : CallResource.Table} {c : CallId}
    (missing : get? table c = none) :
    ⊢ CallResource.Authority (GF := GF) name table ==∗
      CallResource.Authority name (Iris.Std.insert table c ∅) ∗ CallResource.Fragment name c ∅ :=
  ghost_map_insert c ∅ missing

/-- Update the existing full call payload and add the fresh Reserved tag and
both byte views. The pure restoration identifies the physical endpoint of
these authorities, and the lookup conditions exclude conflicting fragments. -/
theorem own_retag (names : Names) {table : CallResource.Table} {prior : CallResource.Payload}
    {c : CallId} {tags : TagView.Table} {tag : Sparse.NumericTag} {loc : Location}
    {mt ms : HeapView.Map} {vt vs : Sparse.Scalar} {t s : Sparse.State} {scalar : OpenCall.ScalarRel}
    (missingTag : get? tags tag = none)
    (missingT : get? mt (tag, loc.1) = none) (missingS : get? ms (tag, loc.1) = none)
    (callT : CallResource.Interprets (Iris.Std.insert table c (addEnsuringAccess prior tag loc)) t)
    (callS : CallResource.Interprets (Iris.Std.insert table c (addEnsuringAccess prior tag loc)) s)
    (interpret : TagView.Mixed.Interpretation (Iris.Std.insert tags tag .reserved)
      (TagView.Mixed.writeByte mt tag loc vt) (TagView.Mixed.writeByte ms tag loc vs) t s)
    (states : StateRel scalar
      (heapletProjection s.blocks.layout (Iris.Std.insert tags tag .reserved)
        (TagView.Mixed.writeByte mt tag loc vt))
      (callProjection s.blocks.layout (Iris.Std.insert table c (addEnsuringAccess prior tag loc))) t s) :
    ⊢ CallResource.Authority (GF := GF) names.calls table -∗ CallResource.Fragment names.calls c prior -∗
      TagView.Authority names.tags tags -∗ ghost_map_auth names.target (.own 1) mt -∗
      ghost_map_auth names.source (.own 1) ms ==∗
      World names scalar (Iris.Std.insert table c (addEnsuringAccess prior tag loc)) (Iris.Std.insert tags tag .reserved)
        (TagView.Mixed.writeByte mt tag loc vt) (TagView.Mixed.writeByte ms tag loc vs) t s ∗
      CallResource.Fragment names.calls c (addEnsuringAccess prior tag loc) ∗ Writer names .reserved loc tag vt vs := by
  iintro calls call kinds target source
  iunfold CallResource.Authority at calls
  iunfold CallResource.Fragment at call
  imod (ghost_map_update (γ := names.calls) (m := table) (k := c) (v := prior) (addEnsuringAccess prior tag loc)) $$ calls call with ⟨calls, call⟩
  imod (TagView.insert (next := .reserved) missingTag (iprop(True))) $$ [kinds] with ⟨kinds, writer, _⟩
  · iframe kinds
  imod (ghost_map_insert (γ := names.target) (m := mt) (tag, loc.1) (TagView.Mixed.byteAt loc.2 vt) missingT) $$ target with ⟨target, byteT⟩
  imod (ghost_map_insert (γ := names.source) (m := ms) (tag, loc.1) (TagView.Mixed.byteAt loc.2 vs) missingS) $$ source with ⟨source, byteS⟩
  imodintro
  simp only [World, CallResource.World, CallResource.Authority, CallResource.Fragment, TagView.Mixed.Views,
    TagView.Mixed.writeByte, Writer]
  iframe calls call kinds writer target source byteT byteS
  isplitr []
  · exact pure_intro states
  isplitr []
  · exact pure_intro ⟨callT, callS⟩
  · exact pure_intro interpret

/-- Initialize the linear input at the physical call boundary. The only
operational premise is safety of the source at that boundary. -/
theorem initialize_from_empty (names : Names)
    (safe : Concurrent.PoolSafe (Activation.Step (program 10)) ready) :
    ⊢ World (GF := GF) names Eq ∅ ∅ ∅ ∅ Sparse.empty Sparse.empty ==∗
      Input (Activation.Step (program 10)) (writeWorld (GF := GF) names Eq calls)
        (writerResources names protector payload address writerTag) position ∗
      TagView.Fragment names.tags rootTag .publicTag := by
  simp only [World, CallResource.World, TagView.Mixed.Views]
  iintro ⟨_, ⟨_, calls⟩, ⟨_, tags, target, source⟩⟩
  have publish : ⊢ TagView.Authority (GF := GF) names.tags ∅ ∗ True ==∗
      TagView.Authority names.tags publicTags ∗ TagView.Fragment names.tags rootTag .publicTag ∗ True :=
    own_allocation (by rfl) (iprop(True))
  have startCall : ⊢ CallResource.Authority (GF := GF) names.calls ∅ ==∗
      CallResource.Authority names.calls openCalls ∗ CallResource.Fragment names.calls protector ∅ :=
    own_open_call (by rfl)
  imod publish $$ [tags] with ⟨tags, rootFrag, _⟩
  · iframe tags
  imod startCall $$ calls with ⟨calls, call⟩
  imod (own_retag names (prior := (∅ : CallResource.Payload))
    (vt := .poison) (vs := .poison) (loc := address) (tag := writerTag)
    (mt := (∅ : HeapView.Map)) (ms := (∅ : HeapView.Map))
    (by rfl) (by rfl) (by rfl) interprets interprets interpretation related) $$
    calls call tags target source with ⟨world, call, writer⟩
  imodintro
  simp only [Input, writeWorld, writerResources, position, ready, calls, payload, protectedTags, views]
  iframe rootFrag world call writer
  exact pure_intro ⟨safe, rfl, rfl⟩

end Iris
end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain

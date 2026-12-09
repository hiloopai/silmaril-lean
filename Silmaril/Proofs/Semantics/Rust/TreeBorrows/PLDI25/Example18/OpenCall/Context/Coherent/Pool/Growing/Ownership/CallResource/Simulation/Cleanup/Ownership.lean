module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup
open Iris Iris.Algebra Iris.BI Iris.Std.PartialMap
open ProtectorEnd (EndPlan ActivatedExit)
open TagView.Mixed (Interpretation Projects writeByte byteAt)

attribute [local instance] lexOrd

private theorem view_empty {tag : Sparse.NumericTag} {loc : Location} :
    TagView.viewByte (∅ : HeapView.Map) tag loc = none := by
  simp [TagView.viewByte, Iris.Std.get?_empty]

private theorem view_at {tag another : Sparse.NumericTag} {loc other : Location}
    {v : Sparse.Scalar} (found : TagView.viewByte (writerView tag loc v) another other ≠ none) :
    another = tag ∧ other = loc := by
  by_cases sameKey : (tag, loc.1) = (another, other.1)
  · obtain ⟨sameTag, sameBlock⟩ := Prod.mk.inj sameKey
    refine ⟨sameTag.symm, Prod.ext sameBlock.symm ?_⟩
    apply Classical.byContradiction
    intro apart
    exact found (by simp [TagView.viewByte, writerView, writeByte, byteAt, Iris.Std.LawfulPartialMap.get?_insert,
      sameKey, Ne.symm apart, Iris.Std.get?_empty])
  · exact (found (by simp [TagView.viewByte, writerView, writeByte, Iris.Std.LawfulPartialMap.get?_insert,
      sameKey, Iris.Std.get?_empty])).elim

private theorem view_selected (loc : Location) (tag : Sparse.NumericTag) (v : Sparse.Scalar) :
    TagView.viewByte (writerView tag loc v) tag loc = some v := by
  simp [TagView.viewByte, writerView, writeByte, byteAt, Iris.Std.LawfulPartialMap.get?_insert]

/-- The represented singleton writer can only justify privacy at its own
byte, regardless of the physical heap domain. -/
theorem writer_private_at {layout : Sparse.Layout} {kinds : TagView.Table} {owners : CallMap}
    {tag : Sparse.NumericTag} {loc other : Location} {value : Sparse.Scalar}
    (held : (heapletProjection layout kinds (writerView tag loc value)).privateAt owners other) :
    other = loc := by
  rcases held with ⟨b, _, found⟩ | ⟨_, _, _, ⟨b, _, _, found⟩, _⟩
  all_goals exact (view_at (tag := tag) (another := b) (v := value)
    (fun missing => by simp [missing] at found)).2

/-- Empty represented target views cannot support a private location. -/
theorem no_private_empty {layout : Sparse.Layout} {kinds : TagView.Table} {owners : CallMap}
    {loc : Location} : ¬ (heapletProjection layout kinds ∅).privateAt owners loc := by
  intro held
  rcases held with ⟨_, _, present⟩ | ⟨_, _, _, ⟨_, _, _, present⟩, _⟩ <;>
    simp only [view_empty, Option.isSome_none, Bool.false_eq_true] at present

/-- The active view and the selected ensuring-access entry give the
directional private witness used before publication. -/
theorem writer_is_private {layout : Sparse.Layout} {kinds : TagView.Table} {c : CallId} {payload : Payload}
    {tag : Sparse.NumericTag} {loc : Location} {value : Sparse.Scalar}
    (kind : get? kinds tag = some .active) (ensures : Ensures payload tag loc) :
    (heapletProjection layout kinds (writerView tag loc value)).privateAt
      (callProjection layout (callEntry c payload)) loc := by
  have found : get? (callEntry c payload) c = some payload := Iris.Std.get?_insert_eq rfl
  obtain ⟨entries, projected, member⟩ := projected_ensures (layout := layout) found ensures
  exact .inr ⟨c, layout.path loc.1 tag, entries, ⟨tag, rfl, kind, by rw [view_selected]; rfl⟩,
    projected, member⟩

private theorem no_projects (kinds : TagView.Table) (s : Sparse.State) :
    Projects kinds ∅ s := by
  constructor
  · intro _ _ _ found
    simp [Iris.Std.get?_empty] at found
  · intro _ _ _ _ _ found _
    simp [Iris.Std.get?_empty] at found
  · intro _ _ _ _ _ found
    rw [view_empty] at found
    cases found

private theorem empty_interpretation {kinds : TagView.Table} {t s : Sparse.State}
    (fresh : ∀ {tag kind}, get? kinds tag = some kind → tag < t.nextTag ∧ tag < s.nextTag) :
    Interpretation kinds ∅ ∅ t s :=
  ⟨fresh, no_projects kinds t, no_projects kinds s, fun _ _ => rfl⟩

private theorem empty_calls (s : Sparse.State) : Interprets ∅ s := by
  constructor <;> intros <;> simp_all [Iris.Std.get?_empty]

private theorem empty_payload {c : CallId} {s : Sparse.State} (live : c ∈ s.calls) :
    Interprets (callEntry c ∅) s := by
  have only {i : CallId} {payload : Payload} (found : get? (callEntry c ∅) i = some payload) :
      i = c ∧ payload = ∅ := by
    by_cases same : c = i
    · subst i
      simpa [callEntry, Iris.Std.LawfulPartialMap.get?_insert, eq_comm] using found
    · simp [callEntry, Iris.Std.LawfulPartialMap.get?_insert, same, Iris.Std.get?_empty] at found
  constructor
  · intro i _ found
    rw [(only found).1]
    exact live
  · intro _ _ _ _ found inner
    rw [(only found).2, Iris.Std.get?_empty] at inner
    cases inner
  · intro _ _ _ _ _ _ found inner _
    rw [(only found).2, Iris.Std.get?_empty] at inner
    cases inner
  · intro i j p q a xs ys left right _ _
    exact (only left).1.trans (only right).1.symm

private theorem projection_of_empty (layout : Sparse.Layout) (i : CallId) :
    callProjection layout ∅ i = none := by
  simp [callProjection, Iris.Std.get?_empty]

private theorem projection_of_empty_payload {layout : Sparse.Layout} {c i : CallId}
    {p : List (Tag × Location)} (found : callProjection layout (callEntry c ∅) i = some p) : i = c := by
  apply Classical.byContradiction
  intro apart
  simp [callProjection, callEntry, Iris.Std.LawfulPartialMap.get?_insert, Ne.symm apart,
    Iris.Std.get?_empty] at found

private theorem calls_of_public {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {t s : Sparse.State} {view : HeapletView} {owners : CallMap}
    (held : StateRel scalar view owners t s)
    (pub : ∀ loc, (t.heap loc).isSome = true → PublicAt scalar t.heap s.heap loc)
    {table : Table} (live : ∀ {i p}, callProjection s.blocks.layout table i = some p → i ∈ t.calls)
    (unique : (callProjection s.blocks.layout table).uniqueOwner) :
    StateRel scalar (heapletProjection s.blocks.layout kinds ∅) (callProjection s.blocks.layout table) t s :=
  ⟨held.heapDomain, held.blocks, held.nextTag, held.nextCall, held.calls,
    fun loc present => .inl (pub loc present), fun _ _ found => live found, unique⟩

private theorem public_of_empty_view {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {t s : Sparse.State} {owners : CallMap}
    (held : StateRel scalar (heapletProjection s.blocks.layout kinds ∅) owners t s)
    (loc : Location) (present : (t.heap loc).isSome = true) : PublicAt scalar t.heap s.heap loc := by
  rcases held.heap loc present with pubAt | ⟨tag, _, found⟩ | ⟨_, _, _, ⟨tag, _, _, found⟩, _⟩
  · exact pubAt
  all_goals rw [view_empty] at found; cases found

section Iris

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
local bi (IProp GF)

omit [CallResource.Resource GF] [TagView.Resource GF] in
private theorem view_rewrite (name : GName) {a b : HeapView.Map} (eq : a = b) :
    ghost_map_auth (GF := GF) name (.own 1) a ⊢ ghost_map_auth name (.own 1) b := by
  rw [eq]

omit [TagView.Resource GF] [HeapView.Resource GF] in
private theorem call_rewrite (name : GName) {a b : Table} (eq : a = b) :
    ghost_map_auth (GF := GF) name (.own 1) a ⊢ ghost_map_auth name (.own 1) b := by
  rw [eq]


theorem publish_observed_keep (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {loc : Location} {tag : Sparse.NumericTag} {c : CallId} {entries : ProtectionMap}
    {t s : Sparse.State} {vt vs : Sparse.Scalar}
    (agree : scalar vt vs) (frame : IProp GF) :
    ⊢ World names scalar (callEntry c (writerPayload tag entries)) kinds
          (writerView tag loc vt) (writerView tag loc vs) t s ∗
        Fragment names.calls c (writerPayload tag entries) ∗ Writer names .active loc tag vt vs ∗ frame ==∗
      PublicWorld names scalar (callEntry c (writerPayload tag entries)) (Iris.Std.insert kinds tag .publicTag) t s ∗
        Fragment names.calls c (writerPayload tag entries) ∗ TagView.Fragment names.tags tag .publicTag ∗ frame ∗
        ⌜t.heap loc = some vt ∧ s.heap loc = some vs⌝ := by
  simp only [Simulation.World, CallResource.World, CallResource.Authority, CallResource.Fragment, Writer,
    TagView.Mixed.Views, PublicWorld]
  iintro ⟨world, token, selected, frame⟩
  icases world with ⟨%related, allCalls, allViews⟩
  icases allCalls with ⟨%oldCalls, calls⟩
  icases allViews with ⟨%mixed, kinds, left, right⟩
  icases selected with ⟨writer, leftByte, rightByte⟩
  have oldKind : ⊢ TagView.Authority (GF := GF) names.tags kinds ∗ TagView.Fragment names.tags tag .active -∗
      ⌜get? kinds tag = some .active⌝ ∗ TagView.Authority names.tags kinds ∗ TagView.Fragment names.tags tag .active :=
    TagView.lookup
  ihave ⟨%isActive, kinds, writer⟩ := oldKind $$ [$kinds $writer]
  have byteT := (mixed.target.control isActive (view_selected loc tag vt)).1
  have byteS := (mixed.source.control isActive (view_selected loc tag vs)).1
  have watched : PublicAt scalar t.heap s.heap loc := by
    intro value atByte
    cases Option.some.inj (byteT.symm.trans atByte)
    exact ⟨vs, byteS, agree⟩
  have publicBytes : ∀ l, (t.heap l).isSome = true → PublicAt scalar t.heap s.heap l := by
    intro l present
    rcases related.heap l present with pubAt | privateAt
    · exact pubAt
    · exact (writer_private_at privateAt).symm ▸ watched
  have state : StateRel scalar (heapletProjection s.blocks.layout (Iris.Std.insert kinds tag .publicTag) ∅)
      (callProjection s.blocks.layout (callEntry c (writerPayload tag entries))) t s :=
    calls_of_public related publicBytes (fun h => related.live _ _ h) related.uniqueOwner
  have valid := empty_interpretation (kinds := Iris.Std.insert kinds tag .publicTag) (t := t) (s := s) (by
    intro another kind found
    by_cases same : tag = another
    · subst another
      exact mixed.fresh isActive
    · exact mixed.fresh (by simpa [Iris.Std.LawfulPartialMap.get?_insert, same] using found))
  imod (TagView.update (next := .publicTag) (by decide : TagView.Kind.active ≠ .publicTag)
    (iprop(True))) $$ [kinds writer] with ⟨kinds, published, _⟩
  · iframe kinds writer
  imod (ghost_map_delete (tag, loc.1) (byteAt loc.2 vt)) $$ left leftByte with left
  imod (ghost_map_delete (tag, loc.1) (byteAt loc.2 vs)) $$ right rightByte with right
  have dropView (v : Sparse.Scalar) : Iris.Std.delete (writerView tag loc v) (tag, loc.1) = ∅ := by
    apply Std.ExtTreeMap.ext_getElem?
    intro key
    change get? (Iris.Std.delete (writerView tag loc v) (tag, loc.1)) key = get? (∅ : HeapView.Map) key
    by_cases same : (tag, loc.1) = key <;>
      simp [writerView, writeByte, Iris.Std.LawfulPartialMap.get?_delete,
        Iris.Std.LawfulPartialMap.get?_insert, same, Iris.Std.get?_empty]
  ihave left := view_rewrite names.target (dropView vt) $$ left
  ihave right := view_rewrite names.source (dropView vs) $$ right
  have lookups := And.intro byteT byteS
  imodintro
  iframe calls token kinds published left right frame %lookups
  isplitr []
  · exact pure_intro state
  isplitr []
  · exact pure_intro oldCalls
  · exact pure_intro valid

theorem publish_observed (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {loc : Location} {tag : Sparse.NumericTag} {c : CallId} {entries : ProtectionMap}
    {t s : Sparse.State} {vt vs : Sparse.Scalar}
    (agree : scalar vt vs) (frame : IProp GF) :
    ⊢ World names scalar (callEntry c (writerPayload tag entries)) kinds
          (writerView tag loc vt) (writerView tag loc vs) t s ∗
        Fragment names.calls c (writerPayload tag entries) ∗ Writer names .active loc tag vt vs ∗ frame ==∗
      PublicWorld names scalar (callEntry c ∅) (Iris.Std.insert kinds tag .publicTag) t s ∗
        Fragment names.calls c ∅ ∗ TagView.Fragment names.tags tag .publicTag ∗ frame ∗
        ⌜t.heap loc = some vt ∧ s.heap loc = some vs⌝ := by
  iintro resources
  imod (publish_observed_keep names agree frame) $$ resources with ⟨world, token, published, frame, %lookups⟩
  isimp only [PublicWorld, Simulation.World, CallResource.World, CallResource.Authority] at world
  icases world with ⟨%related, ⟨%oldCalls, calls⟩, views⟩
  have liveT : c ∈ t.calls := oldCalls.1.live
    (show get? (callEntry c (writerPayload tag entries)) c = some (writerPayload tag entries) from Iris.Std.get?_insert_eq rfl)
  have liveS : c ∈ s.calls := related.calls.symm ▸ liveT
  have state : StateRel scalar (heapletProjection s.blocks.layout (Iris.Std.insert kinds tag .publicTag) ∅)
      (callProjection s.blocks.layout (callEntry c ∅)) t s :=
    calls_of_public related (public_of_empty_view related)
      (fun found => (projection_of_empty_payload found).symm ▸ liveT)
      (fun _ _ _ _ _ _ _ found₁ found₂ _ _ =>
        (projection_of_empty_payload found₁).trans (projection_of_empty_payload found₂).symm)
  iunfold Fragment at token
  imod (ghost_map_update (∅ : Payload)) $$ calls token with ⟨calls, token⟩
  have changeCall : Iris.Std.insert (callEntry c (writerPayload tag entries)) c (∅ : Payload) = callEntry c ∅ := by
    apply Std.ExtTreeMap.ext_getElem?
    intro i
    change get? (Iris.Std.insert (callEntry c (writerPayload tag entries)) c (∅ : Payload)) i = get? (callEntry c ∅) i
    by_cases same : c = i <;> simp [callEntry, Iris.Std.LawfulPartialMap.get?_insert, same]
  ihave calls := call_rewrite names.calls changeCall $$ calls
  imodintro
  simp only [PublicWorld, Simulation.World, CallResource.World, CallResource.Authority, Fragment]
  have live := And.intro (empty_payload liveT) (empty_payload liveS)
  iframe %state %live calls views token published frame %lookups


theorem publish (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {loc : Location} {tag : Sparse.NumericTag} {c : CallId} {entries : ProtectionMap}
    {t s : Sparse.State} {vt vs : Sparse.Scalar}
    (agree : scalar vt vs) (frame : IProp GF) :
    ⊢ World names scalar (callEntry c (writerPayload tag entries)) kinds
          (writerView tag loc vt) (writerView tag loc vs) t s ∗
        Fragment names.calls c (writerPayload tag entries) ∗ Writer names .active loc tag vt vs ∗ frame ==∗
      PublicWorld names scalar (callEntry c ∅) (Iris.Std.insert kinds tag .publicTag) t s ∗
        Fragment names.calls c ∅ ∗ TagView.Fragment names.tags tag .publicTag ∗ frame := by
  iintro resources
  imod (publish_observed names agree frame) $$ resources with ⟨world, call, tag, frame, _⟩
  imodintro
  iframe world call tag frame

private theorem access_of_end {s : Sparse.State} {c : CallId} {plan : EndPlan} {b : Sparse.Blocks}
    (live : c ∈ s.calls)
    (run : ProtectorEnd.endCall s c plan = some { s with blocks := b, calls := s.calls.filter (· != c) }) :
    ProtectorEnd.accessAll s.blocks s.calls c plan = some b := by
  cases access : ProtectorEnd.accessAll s.blocks s.calls c plan with
  | none => simp [ProtectorEnd.endCall, live, access] at run
  | some out =>
    simp [ProtectorEnd.endCall, live, access] at run
    cases run
    rfl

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
          PublicWorld names scalar ∅ kinds next back ∗ post next back) := by
  simp only [PublicWorld, Simulation.World, CallResource.World, CallResource.Authority,
    TagView.Mixed.Views]
  iintro ⟨world, frame⟩
  icases world with ⟨%related, allCalls, allViews⟩
  icases allCalls with ⟨%interprets, calls⟩
  icases allViews with ⟨%mixed, kinds, left, right⟩
  have liveS : c ∈ s.calls := interprets.2.live (show get? (callEntry c payload) c = some payload from Iris.Std.get?_insert_eq rfl)
  have liveT : c ∈ t.calls := related.calls ▸ liveS
  have coverT := ProtectorEnd.target_covers (call := c) related.blocks cover shape
  obtain ⟨lb, rb, sourceEnd, targetEnd, closedBlocks, _⟩ :=
    ProtectorEnd.endCall_match liveS related.calls related.blocks cover shape
  have targetAccess := access_of_end liveT (by simpa only [related.calls] using targetEnd)
  have sourceAccess := access_of_end liveS sourceEnd
  let afterT := { t with blocks := rb, calls := t.calls.filter (· != c) }
  let afterS := { s with blocks := lb, calls := s.calls.filter (· != c) }
  have redT : SuffixStep t (exit c) (.inl afterExit) afterT :=
    suffix_step_exit_iff.mpr (Example18.step_exit_iff.mpr ⟨rfl, plan, rb, liveT, coverT, targetAccess, rfl⟩)
  have redS : SuffixStep s (exit c) (.inl afterExit) afterS :=
    suffix_step_exit_iff.mpr (Example18.step_exit_iff.mpr ⟨rfl, plan, lb, liveS, cover, sourceAccess, rfl⟩)
  have deleted : Iris.Std.delete (callEntry c payload) c = (∅ : Table) := by
    apply Std.ExtTreeMap.ext_getElem?
    intro i
    change get? (Iris.Std.delete (callEntry c payload) c) i = get? (∅ : Table) i
    by_cases same : c = i <;>
      simp [callEntry, Iris.Std.LawfulPartialMap.get?_delete, Iris.Std.LawfulPartialMap.get?_insert, same, Iris.Std.get?_empty]
  have state : StateRel scalar (heapletProjection afterS.blocks.layout kinds ∅)
      (callProjection afterS.blocks.layout ∅) afterT afterS := by
    refine ⟨related.heapDomain, closedBlocks, related.nextTag, related.nextCall,
      congrArg (List.filter (· != c)) related.calls, ?_, ?_, ?_⟩
    · intro loc present
      exact .inl (public_of_empty_view related loc present)
    · intro i p found
      rw [projection_of_empty] at found
      cases found
    · intro i j a b tag loc other found
      rw [projection_of_empty] at found
      cases found
  imodintro
  isplitr
  · exact pure_intro ⟨afterT, redT⟩
  iintro %next %out %actual
  obtain ⟨rfl, plan', blocks, _, covers', access', rfl⟩ := Example18.step_exit_iff.mp (suffix_step_exit_iff.mp actual)
  cases ProtectorEnd.accessAll_eq_of_covers covers' coverT access' targetAccess
  imod (release afterT afterS redT redS) $$ frame with ⟨token, post⟩
  iunfold Fragment at token
  imod (ghost_map_delete c payload) $$ calls token with calls
  ihave calls := call_rewrite names.calls deleted $$ calls
  imodintro
  iexists afterS
  iframe calls kinds left right post
  isplitr []
  · ipureintro
    exact ⟨rfl, redS, by simp, by simp [afterS], rfl, rfl⟩
  isplitr []
  · exact pure_intro state
  isplitr []
  · exact pure_intro ⟨empty_calls afterT, empty_calls afterS⟩
  · exact pure_intro (empty_interpretation mixed.fresh)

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
  close_payload_with names cover shape frame post release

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
          PublicWorld names scalar ∅ kinds next back ∗ frame) := by
  exact close_with names cover shape (iprop(Fragment names.calls c ∅ ∗ frame)) (fun _ _ => frame)
    (by
      intro _ _ _ _
      iintro ⟨call, rest⟩
      imodintro
      iframe call rest)

/-- Recover the exact deallocation effect of the selected physical head. -/
theorem free_effect {s next : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    (actual : PrefixHead (.free (.place ⟨loc, tag, 1⟩)) s (.val [.poison]) next []) :
    next = freeCell s loc := by
  cases actual with
  | headImpure expr bor =>
    cases expr
    cases bor
    rfl

/-- A physical public free deletes the allocation while preserving the
remaining public bytes, index tables, and the persistent public tag. -/
theorem free_public (names : Names) {scalar : OpenCall.ScalarRel} {kinds : TagView.Table}
    {t s next back : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    (target : PrefixHead (.free (.place ⟨loc, tag, 1⟩)) t (.val [.poison]) next [])
    (source : PrefixHead (.free (.place ⟨loc, tag, 1⟩)) s (.val [.poison]) back [])
    (frame : IProp GF) :
    ⊢ PublicWorld names scalar ∅ kinds t s ∗ TagView.Fragment names.tags tag .publicTag ∗ frame -∗
      PublicWorld names scalar ∅ kinds next back ∗ TagView.Fragment names.tags tag .publicTag ∗ frame := by
  cases free_effect target
  cases free_effect source
  simp only [PublicWorld, Simulation.World, CallResource.World, TagView.Mixed.Views]
  iintro ⟨world, published, frame⟩
  icases world with ⟨%related, allCalls, allViews⟩
  icases allCalls with ⟨_, calls⟩
  icases allViews with ⟨%mixed, kinds, left, right⟩
  have state : StateRel scalar (heapletProjection (freeCell s loc).blocks.layout kinds ∅)
      (callProjection (freeCell s loc).blocks.layout ∅) (freeCell t loc) (freeCell s loc) := by
    refine ⟨?_, ?_, related.nextTag, related.nextCall, related.calls, ?_, ?_, ?_⟩
    · intro l
      by_cases here : l = loc <;> simp [freeCell, here, related.heapDomain]
    · intro b
      by_cases here : b = loc.1
      · simp [freeCell, here, ProtectorEnd.BlockEqual]
      · simpa [freeCell, here] using related.blocks b
    · intro l present
      by_cases here : l = loc
      · simp [freeCell, here] at present
      · have old : (t.heap l).isSome = true := by simpa [freeCell, here] using present
        exact .inl (by simpa [PublicAt, freeCell, here] using public_of_empty_view related l old)
    · intro _ _ found
      rw [projection_of_empty] at found
      cases found
    · intro _ _ _ _ _ _ _ found
      rw [projection_of_empty] at found
      cases found
  iframe calls kinds left right published frame
  isplitr []
  · exact pure_intro state
  isplitr []
  · exact pure_intro ⟨empty_calls _, empty_calls _⟩
  · exact pure_intro (empty_interpretation mixed.fresh)

end Iris

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup

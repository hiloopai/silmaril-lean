module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Control
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
open Iris Iris.Algebra Iris.Std Iris.Std.PartialMap Iris.BI ProofMode

attribute [local instance] lexOrd

variable {tags : Table} {ms mt : HeapView.Map} {t s s' : Sparse.State}
variable {loc : Location} {tag : Sparse.NumericTag} {old : Sparse.Scalar} {stored : Int}
variable {kind : Kind} {program : Program} {tail : Source.Expr} {out : Thread}

theorem untouched {key : HeapView.Key} (apart : (tag, loc.1) ≠ key) :
    get? (writeByte ms tag loc (.integer stored)) key = get? ms key :=
  get?_insert_ne apart

private theorem written_view {key : HeapView.Key} (same : (tag, loc.1) = key) :
    get? (writeByte ms tag loc (.integer stored)) key = some (byteAt loc.2 (.integer stored)) :=
  get?_insert_eq same

private theorem old_view {key : HeapView.Key} {bytes : HeapView.Contents}
    (selected : get? ms (tag, loc.1) = some (byteAt loc.2 old))
    (found : get? (writeByte ms tag loc (.integer stored)) key = some bytes) :
    ∃ contents, get? ms key = some contents := by
  by_cases same : (tag, loc.1) = key
  · subst key
    exact ⟨_, selected⟩
  · exact ⟨_, (untouched same).symm.trans found⟩

theorem same_domain
    (selected : get? ms (tag, loc.1) = some (byteAt loc.2 old))
    (other : Sparse.NumericTag) (observed : Location) :
    (viewByte (writeByte ms tag loc (.integer stored)) other observed).isSome =
      (viewByte ms other observed).isSome := by
  by_cases same : (tag, loc.1) = (other, observed.1)
  · have before : get? ms (other, observed.1) = some (byteAt loc.2 old) := same ▸ selected
    rw [viewByte, viewByte, written_view same, before]
    by_cases sameOffset : loc.2 = observed.2 <;>
      simp [byteAt, LawfulPartialMap.get?_insert, get?_empty, sameOffset]
  · rw [viewByte, viewByte, untouched same]

theorem selected_byte (selected : get? ms (tag, loc.1) = some (byteAt loc.2 old)) :
    viewByte ms tag loc = some old := by
  rw [viewByte, selected]
  exact get?_insert_eq rfl

private theorem other_of_key {other : Sparse.NumericTag} {block : Block} {bytes : HeapView.Contents}
    (held : Projects tags ms s)
    (selected : get? ms (tag, loc.1) = some (byteAt loc.2 old))
    (found : get? ms (other, block) = some bytes) (apart : (tag, loc.1) ≠ (other, block)) :
    other ≠ tag := by
  intro same
  subst other
  exact apart (Prod.ext rfl (held.oneBlock selected found))

/-- Restore one side once the physical control of the selected byte has been
derived. The other keys use the actual store's public or disjoint frame. -/
theorem restore_side {nextTags : Table} (held : Projects tags ms s)
    (separated : PrivateSeparated tags ms tag loc.1)
    (writer : get? nextTags tag = some kind)
    (siblings : ∀ {other : Sparse.NumericTag}, other ≠ tag → get? nextTags other = get? tags other)
    (selected : get? ms (tag, loc.1) = some (byteAt loc.2 old))
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (control : Control kind s' loc tag (.integer stored)) :
    Projects nextTags (writeByte ms tag loc (.integer stored)) s' := by
  constructor
  · intro observed block bytes found
    by_cases same : (tag, loc.1) = (observed, block)
    · cases same
      refine ⟨kind, writer, fun _ empty => ?_⟩
      have eq := Option.some.inj ((written_view rfl).symm.trans found)
      have entry : get? (byteAt loc.2 (.integer stored)) loc.2 = some (.integer stored) :=
        get?_insert_eq rfl
      rw [eq.trans empty, get?_empty] at entry
      contradiction
    · have before := (untouched same).symm.trans found
      obtain ⟨priorKind, atKind, nonempty⟩ := held.kind before
      exact ⟨priorKind, (siblings (other_of_key held selected before same)).trans atKind, nonempty⟩
  · intro tag first second xs ys x y
    obtain ⟨_, xOld⟩ := old_view selected x
    obtain ⟨_, yOld⟩ := old_view selected y
    exact held.oneBlock xOld yOld
  · intro other watched value tk exactKind seen
    by_cases same : (tag, loc.1) = (other, watched.1)
    · have equalTag : other = tag := (congrArg Prod.fst same).symm
      have equalBlock : watched.1 = loc.1 := (congrArg Prod.snd same).symm
      have equalOffset : watched.2 = loc.2 := by
        by_cases h : loc.2 = watched.2
        · exact h.symm
        · rw [viewByte, written_view same] at seen
          change get? (byteAt loc.2 (.integer stored)) watched.2 = some value at seen
          rw [byteAt, get?_insert_ne h, get?_empty] at seen
          contradiction
      have sameLoc : watched = loc := Prod.ext equalBlock equalOffset
      subst other
      subst watched
      rw [viewByte, written_view rfl] at seen
      change get? (byteAt loc.2 (.integer stored)) loc.2 = some value at seen
      have newValue : value = .integer stored :=
        (Option.some.inj ((get?_insert_eq rfl).symm.trans seen)).symm
      subst value
      cases Option.some.inj (writer.symm.trans exactKind)
      exact control
    · rw [viewByte, untouched same] at seen
      have oldKey : ∃ bytes, get? ms (other, watched.1) = some bytes := by
        cases h : get? ms (other, watched.1) with
        | none => simp [h] at seen
        | some bytes => exact ⟨bytes, rfl⟩
      obtain ⟨_, before⟩ := oldKey
      have otherTag := other_of_key held selected before same
      have exactBefore := (siblings otherTag).symm.trans exactKind
      have previous : Control tk s watched other value := held.control exactBefore seen
      by_cases block : watched.1 = loc.1
      · have isPublic := separated otherTag (block ▸ before)
        cases Option.some.inj (isPublic.symm.trans exactBefore)
        exact TagView.public_after_store actual previous
      · exact other_control actual block previous

theorem store_counter
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s') :
    s'.nextTag = s.nextTag := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := Activation.literal_store_step_iff.mp actual
  rfl

theorem restore (held : Interpretation tags mt ms t s)
    (separated : PrivateSeparated tags ms tag loc.1)
    (writer : get? tags tag = some kind) (writable : kind = .localTag ∨ kind = .active)
    (selected : get? ms (tag, loc.1) = some (byteAt loc.2 old))
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s') :
    Interpretation tags mt (writeByte ms tag loc (.integer stored)) t s' := by
  have control : Control kind s' loc tag (.integer stored) := by
    have before := held.source.control writer (selected_byte selected)
    rcases writable with rfl | rfl
    · exact local_after_store actual before
    · exact active_after_store actual before
  refine ⟨?_, held.target, restore_side held.source separated writer (fun _ => rfl)
    selected actual control, ?_⟩
  · intro tg tk found
    rw [store_counter actual]
    exact held.fresh found
  · intro tg watched
    exact (held.domains tg watched).trans (same_domain selected tg watched).symm

theorem projected_alias_disabled {other : Sparse.NumericTag} {value : Sparse.Scalar} {tree : Sparse.Tree}
    {item : Sparse.Item} (held : Projects tags ms s)
    (publicKind : get? tags other = some .publicTag) (byte : viewByte ms other loc = some value)
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (atBlock : s'.blocks loc.1 = some tree) (member : item ∈ tree) (tagAt : item.info.tag = other) :
    item.effective loc.2 = ⟨.initialized, .disabled⟩ := by
  have control : PublicControl s loc other value := held.control publicKind byte
  obtain ⟨_, _, before, next, beforeAt, writing, rfl⟩ := Activation.literal_store_step_iff.mp actual
  have same : next = tree := Option.some.inj (by simpa [replaceBlock] using atBlock)
  subst tree
  have covered : loc.2 ∈ (⟨loc, tag, 1⟩ : Sparse.Place).offsets := by simp [Sparse.Place.offsets]
  have notLive := TagView.public_invalidated beforeAt control Nat.one_ne_zero covered writing member tagAt
  cases h : item.effective loc.2 with
  | mk init perm =>
    by_cases isDisabled : perm = .disabled
    · subst perm
      cases init with
      | initialized => rfl
      | lazy => exact (notLive (by simp [Live, h])).elim
    · exact (notLive (fun _ => by simpa [h] using isDisabled)).elim

theorem alias_disabled {other : Sparse.NumericTag} {value : Sparse.Scalar} {tree : Sparse.Tree}
    {item : Sparse.Item} (held : Interpretation tags mt ms t s)
    (publicKind : get? tags other = some .publicTag) (byte : viewByte ms other loc = some value)
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (atBlock : s'.blocks loc.1 = some tree) (member : item ∈ tree) (tagAt : item.info.tag = other) :
    item.effective loc.2 = ⟨.initialized, .disabled⟩ :=
  projected_alias_disabled held.source publicKind byte actual atBlock member tagAt

section Iris

variable {GF : BundledGFunctors} [Resource GF] [HeapView.Resource GF]
variable {tagName targetName sourceName : GName}

local bi (IProp GF)

theorem store
    (separated : PrivateSeparated tags ms tag loc.1) (writable : kind = .localTag ∨ kind = .active)
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (frame : IProp GF) :
    ⊢ Views tagName targetName sourceName tags mt ms t s ∗ Fragment tagName tag kind ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 old) ∗ frame ==∗
      Views tagName targetName sourceName tags mt (writeByte ms tag loc (.integer stored)) t s' ∗
        Fragment tagName tag kind ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer stored)) ∗ frame := by
  unfold Views Authority Fragment writeByte
  iintro ⟨⟨%held, tags, target, source⟩, tag, bytes, frame⟩
  icombine tags tag gives %exactKind
  icombine source bytes gives %lookup
  have next := restore held separated exactKind writable lookup actual
  imod ghost_map_update (byteAt loc.2 (.integer stored)) $$ source bytes with ⟨source, bytes⟩
  imodintro
  iframe tags target source tag bytes frame
  ipureintro
  exact next

end Iris

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed

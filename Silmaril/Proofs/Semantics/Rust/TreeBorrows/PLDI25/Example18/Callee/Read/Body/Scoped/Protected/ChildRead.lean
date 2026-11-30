module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Close

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected
open Entry (reservedChild newChild)
open PhaseScheduler (Model)

private theorem same_item {item : Sparse.Item} {calls : List CallId} {path : Tag} {off : Int}
    {permission : LazyPermission} (entry : item.entries off = some permission)
    (step : item.readAt calls path off = some permission) :
    item.read calls path [off] = some item := by
  have entries : (fun o => if o = off then item.readAt calls path o else item.entries o) = item.entries := by
    funext o
    by_cases eq : o = off
    · subst o
      simp [step, entry]
    · simp [eq]
  simp [Sparse.Item.read, step, entries]

private theorem child_access {blocks : Sparse.Blocks} {root : Sparse.Item} {loc : Location}
    {old via : Sparse.NumericTag} {child : CallId} {calls : List CallId}
    (tree : blocks loc.1 = some (childTree root loc old via child))
    (tag : root.info.tag = old) (different : old ≠ via)
    (path : root.info.path = [old]) (clear : root.info.protector = none)
    (entry : root.entries loc.2 = some ⟨.initialized, .active⟩) :
    blocks.read calls (bytePlace loc via) = some blocks := by
  have rootRead : root.read calls [old, via] [loc.2] = some root := by
    apply same_item entry
    simp [Sparse.Item.readAt, path, clear, Sparse.Item.effective, entry, accessRelation,
      protectorActive, Relation.isLocal, applyAccessPerm, applyAccessPermInner, afterAccessInit]
  let leaf := reservedChild [old] via child loc.2
  have leafRead : leaf.read calls [old, via] [loc.2] = some leaf := by
    apply same_item (permission := ⟨.initialized, .reserved false⟩) (by simp [leaf, reservedChild])
    simp [leaf, Sparse.Item.readAt, reservedChild, newChild, Sparse.ItemInfo.path, Sparse.Item.effective,
      accessRelation, Relation.isLocal, applyAccessPerm, applyAccessPermInner, afterAccessInit]
  have atTree : blocks loc.1 = some [root, leaf] := tree
  have leafTag : leaf.info.tag = via := rfl
  have leafPath : leaf.info.path = [old, via] := rfl
  simp [Sparse.Blocks.read, bytePlace, atTree, tag, different, Sparse.tagPath, leafTag, leafPath,
    Sparse.Place.offsets, List.mapM_cons, rootRead, leafRead, pure]
  funext b
  by_cases eq : b = loc.1 <;> simp_all

theorem live_root_conflicts (loc : Location) (old via : Sparse.NumericTag) {child : CallId}
    {calls : List CallId} (live : child ∈ calls) :
    (reservedChild [old] via child loc.2).readAt calls [old] loc.2 =
      some ⟨.initialized, .reserved true⟩ := by
  simp [Sparse.Item.readAt, reservedChild, newChild, Sparse.ItemInfo.path, Sparse.Item.effective,
    accessRelation, protectorActive, retagProtector, live, Relation.isLocal, applyAccessPerm,
    applyAccessPermInner, afterAccessInit]

private theorem root_access_closed {blocks : Sparse.Blocks} {root : Sparse.Item} {loc : Location}
    {old via : Sparse.NumericTag} {child : CallId} {calls : List CallId}
    (tree : blocks loc.1 = some (childTree root loc old via child))
    (tag : root.info.tag = old) (path : root.info.path = [old]) (clear : root.info.protector = none)
    (entry : root.entries loc.2 = some ⟨.initialized, .active⟩)
    (ended : child ∉ calls) :
    blocks.read calls (bytePlace loc old) = some blocks := by
  have rootRead : root.read calls [old] [loc.2] = some root := by
    apply same_item entry
    simp [Sparse.Item.readAt, path, clear, Sparse.Item.effective, entry, accessRelation,
      protectorActive, Relation.isLocal, applyAccessPerm, applyAccessPermInner, afterAccessInit]
  let leaf := reservedChild [old] via child loc.2
  have leafRead : leaf.read calls [old] [loc.2] = some leaf := by
    apply same_item (permission := ⟨.initialized, .reserved false⟩) (by simp [leaf, reservedChild])
    simp [leaf, Sparse.Item.readAt, reservedChild, newChild, Sparse.ItemInfo.path, Sparse.Item.effective,
      accessRelation, protectorActive, retagProtector, ended, Relation.isLocal, applyAccessPerm,
      applyAccessPermInner, afterAccessInit]
  have atTree : blocks loc.1 = some [root, leaf] := tree
  simp [Sparse.Blocks.read, bytePlace, atTree, tag, path, Sparse.tagPath,
    Sparse.Place.offsets, List.mapM_cons, rootRead, leafRead, pure]
  funext b
  by_cases eq : b = loc.1 <;> simp_all

private theorem tag_facts {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s) :
    root.info.tag = old ∧ root.info.ancestors = [] ∧ old ≠ via := by
  have path := held.rootPath
  have tag : root.info.tag = old := by
    simpa [Sparse.ItemInfo.path] using congrArg List.getLast? path
  have ancestry : root.info.ancestors = [] := by
    simpa [Sparse.ItemInfo.path, tag] using path
  have layout : t.blocks.layout loc.1 = some ((childTree root loc old via child).map Sparse.Item.info) := by
    simp [Sparse.Blocks.layout, held.target]
  have unique := (held.targetWF.metadata.treeValid _ _ layout).2.1
  have different : old ≠ via := by simpa [childTree, reservedChild, newChild, tag] using unique
  exact ⟨tag, ancestry, different⟩

private theorem bytes {m : Model} {loc : Location} {old via : Sparse.NumericTag} {child : CallId}
    {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s) :
    ∃ v w, m.scalarRel v w ∧ t.heap loc = some v ∧ s.heap loc = some w := by
  obtain ⟨_, ancestry, _⟩ := tag_facts held
  have allocated := held.targetWF.roots _ _ held.target root (by simp [childTree]) ancestry loc.2
  rw [held.rootActive] at allocated
  cases found : t.heap loc with
  | none => exact (allocated found).elim
  | some v =>
    obtain ⟨w, source, values⟩ := held.publicByte v found
    exact ⟨v, w, values, rfl, source⟩

theorem live_child_read {m : Model} {loc : Location} {old via : Sparse.NumericTag} {child : CallId}
    {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s) :
    ByteRead m loc via t s := by
  obtain ⟨tag, _, distinct⟩ := tag_facts held
  obtain ⟨v, w, rel, atT, atS⟩ := bytes held
  exact ⟨v, w, rel, atT, atS,
    child_access held.target tag distinct held.rootPath held.rootClear held.rootActive,
    child_access held.source tag distinct held.rootPath held.rootClear held.rootActive⟩

theorem resumed_read {m : Model} {loc : Location} {old via tag : Sparse.NumericTag} {child : CallId}
    {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s)
    (path : tag = old ∨ tag = via) :
    ByteRead m loc tag (closed t child) (closed s child) := by
  obtain ⟨rootTag, _, distinct⟩ := tag_facts held
  obtain ⟨v, w, rel, atT, atS⟩ := bytes held
  rcases path with rfl | rfl
  · exact ⟨v, w, rel, atT, atS,
      root_access_closed held.target rootTag held.rootPath held.rootClear held.rootActive (by simp [closed]),
      root_access_closed held.source rootTag held.rootPath held.rootClear held.rootActive (by simp [closed])⟩
  · exact ⟨v, w, rel, atT, atS,
      child_access held.target rootTag distinct held.rootPath held.rootClear held.rootActive,
      child_access held.source rootTag distinct held.rootPath held.rootClear held.rootActive⟩

theorem resumed_read_iff {m : Model} {loc : Location} {old via tag : Sparse.NumericTag} {child : CallId}
    {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s) :
    ByteRead m loc tag (closed t child) (closed s child) ↔ tag = old ∨ tag = via := by
  refine ⟨?_, resumed_read held⟩
  rintro ⟨_, _, _, _, _, access, _⟩
  by_cases first : tag = old
  · exact .inl first
  by_cases second : tag = via
  · exact .inr second
  have atTree : (closed t child).blocks loc.1 = some (childTree root loc old via child) := held.target
  have rootTag := (tag_facts held).1
  simp [Sparse.Blocks.read, bytePlace, atTree, childTree, rootTag, reservedChild, newChild,
    Ne.symm first, Ne.symm second] at access

theorem copy_byte_head {program : OpenCall.Program} {s : Sparse.State}
    {loc : Location} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (heap : s.heap loc = some value)
    (access : s.blocks.read s.calls (bytePlace loc tag) = some s.blocks) :
    Source.PrimStep (Entry.Allocation.Head program) (.copy (.place (bytePlace loc tag))) s (.val [value]) s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.copyBind (.copyPositive (by simp [bytePlace])
    (by simp [bytePlace, Source.readMem, heap]) access))⟩

theorem copy_byte {m : Model} {loc : Location} {tag : Sparse.NumericTag} {t s : Sparse.State}
    (read : ByteRead m loc tag t s) (framesT framesS : List Source.Frame) :
    Copies m loc tag t s framesT framesS := by
  obtain ⟨v, w, related, heapT, heapS, borrowT, borrowS⟩ := read
  obtain ⟨target, unique⟩ := Scoped.checked framesT (copy_byte_head heapT borrowT)
  exact ⟨v, w, related, target, unique, (Scoped.checked framesS (copy_byte_head heapS borrowS)).1⟩

theorem discard_close_poison {program : OpenCall.Program} (state : Sparse.State)
    (loc : Location) (tag : Sparse.NumericTag) :
    let body : Source.Expr := .copy (.place (bytePlace loc tag))
    Source.PrimStep (Entry.Allocation.Head program) (OpenCall.seq (.val [.poison]) body) state body state [] :=
  ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val [.poison]) rfl))⟩

theorem close_then_copy {m : Model} {loc : Location} {old via tag : Sparse.NumericTag} {child : CallId}
    {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s)
    (path : tag = old ∨ tag = via) : ClosesAndCopies m loc old via tag child t s := by
  let body : Source.Expr := .copy (.place (bytePlace loc tag))
  let frames : List Source.Frame := [.letRhs none body]
  obtain ⟨closeT, _, closeS, world, _, restored, released⟩ := close held frames frames
  obtain ⟨v, w, rel, readT, _, readS⟩ := copy_byte (resumed_read held path) [] []
  have discardT := (Scoped.checked [] (discard_close_poison (program := m.targetProgram) (closed t child) loc tag)).1
  have discardS := (Scoped.checked [] (discard_close_poison (program := m.sourceProgram) (closed s child) loc tag)).1
  exact ⟨v, w, rel, .cons closeT (.cons discardT (.cons readT .refl)),
    .cons closeS (.cons discardS (.cons readS .refl)), world, restored, released⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected

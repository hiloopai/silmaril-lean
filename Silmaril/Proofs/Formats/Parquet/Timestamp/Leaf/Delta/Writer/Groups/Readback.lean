module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.Defs
import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups

theorem emit_fileWire {limits : Limits} {input : Input} {wire : Bytes}
    (written : emit limits input = .ok wire) : FileWire limits input wire := by
  unfold emit at written
  cases checked : Internal.emitChecked limits input with
  | error cause => simp [checked, Except.map] at written
  | ok output =>
    simp [checked, Except.map] at written
    exact written ▸ output.property

theorem readGroup_exact {limits : Limits} {bound : Leaf.Bound} {ordinal start : Nat}
    {placed : Internal.Placed} {slots : List (Option Int64)} {checked : Leaf.Delta.CheckedGroup}
    (read : Leaf.Delta.checkGroup limits.writer.leaf bound ordinal = .ok checked)
    (matched : Internal.GroupMatches start placed slots checked)
    (decoded : Leaf.Delta.decodePage limits.writer.packed limits.writer.leaf.page bound 0 placed.frame 0 = .ok slots) :
    Leaf.Delta.readGroup limits.writer.packed limits.writer.leaf bound ordinal =
      .ok (slots.map (Option.map bound.binding.descriptor.decode)) ∧
    Leaf.Delta.PageWire limits.writer.packed limits.writer.leaf.page bound 0 placed.frame slots := by
  obtain ⟨_, _, frames, _, _, _, codec, _⟩ := matched
  exact ⟨by simp [Leaf.Delta.readGroup, read, codec, frames, decoded, Bind.bind, Except.bind,
    Pure.pure, Except.pure], Leaf.Delta.decodePage_wire decoded⟩

theorem readGroups {limits : Limits} {bound : Leaf.Bound} {stop ordinal start : Nat}
    {pages : List Internal.Placed} {groups : List (List (Option Int64))}
    (checked : GroupsWire limits bound stop ordinal start pages groups) :
    ((List.range' ordinal groups.length).mapM (Leaf.Delta.readGroup limits.writer.packed limits.writer.leaf bound)) =
      .ok (groups.map (List.map (Option.map bound.binding.descriptor.decode))) := by
  induction groups generalizing ordinal start pages with
  | nil => rfl
  | cons slots groups ih =>
    cases pages with
    | nil => cases checked
    | cons page pages =>
      obtain ⟨⟨reader, selected, matched, decoded⟩, rest⟩ := checked
      have group := (readGroup_exact selected matched decoded).1
      simp [List.range'_succ, List.mapM_cons, group, ih rest, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem page_at {limits : Limits} {bound : Leaf.Bound} {stop ordinal start : Nat}
    {pages : List Internal.Placed} {groups : List (List (Option Int64))}
    (checked : GroupsWire limits bound stop ordinal start pages groups)
    {index : Nat} {placed : Internal.Placed} {slots : List (Option Int64)}
    (page : pages[index]? = some placed) (source : groups[index]? = some slots) :
    ∃ group,
      Leaf.Delta.checkGroup limits.writer.leaf bound (ordinal + index) = .ok group ∧
      Internal.GroupMatches placed.start placed slots group ∧
      Leaf.Delta.PageWire limits.writer.packed limits.writer.leaf.page bound 0 placed.frame slots := by
  induction index generalizing ordinal start pages groups with
  | zero =>
    cases pages with
    | nil => cases page
    | cons first pages =>
      cases groups with
      | nil => cases source
      | cons head groups =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at page source
        subst placed slots
        obtain ⟨⟨group, read, matched, decoded⟩, _⟩ := checked
        have h : first.start = start := matched.1
        exact ⟨group, read, h.symm ▸ matched, Leaf.Delta.decodePage_wire decoded⟩
  | succ index ih =>
    cases pages with
    | nil => cases page
    | cons first pages =>
      cases groups with
      | nil => cases source
      | cons head groups =>
        obtain ⟨_, rest⟩ := checked
        have found := ih rest (by simpa using page) (by simpa using source)
        simpa [Nat.add_assoc, Nat.add_comm 1 index] using found

theorem emit_readback {limits : Limits} {input : Input} {wire : Bytes}
    (written : emit limits input = .ok wire) :
    ∃ plan bound,
      Leaf.openLeaf limits.writer.snapshot wire 1 = .ok bound ∧
      Internal.FileMatches limits input wire plan bound ∧
      GroupsWire limits bound plan.dataStop 0 4 plan.pages input.groups ∧
      ((List.range bound.snapshot.groupCount).mapM
        (Leaf.Delta.readGroup limits.writer.packed limits.writer.leaf bound)) =
          .ok (input.groups.map (List.map (Option.map bound.binding.descriptor.decode))) := by
  obtain ⟨plan, bound, _, _, opened, matched, groups⟩ := emit_fileWire written
  have count := matched.2.2.2.1
  refine ⟨plan, bound, opened, matched, groups, ?_⟩
  rw [count, List.range_eq_range']
  exact readGroups groups

end Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups

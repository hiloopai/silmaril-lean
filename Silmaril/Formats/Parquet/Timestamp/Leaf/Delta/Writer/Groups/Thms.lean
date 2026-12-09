module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.Defs
import Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.Readback

public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups

/-- The bounded plan, exact assembled snapshot, and adjoining original group spans. -/
theorem emit_fileWire {limits : Limits} {input : Input} {wire : Bytes}
    (written : emit limits input = .ok wire) : FileWire limits input wire :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.emit_fileWire written

/-- The public indexed reader recovers the ordered optional ticks and exactly
    the original page witness at each certified ordinal. -/
theorem readGroup_exact {limits : Limits} {bound : Leaf.Bound} {ordinal start : Nat}
    {placed : Internal.Placed} {slots : List (Option Int64)} {checked : Delta.CheckedGroup}
    (read : Delta.checkGroup limits.writer.leaf bound ordinal = .ok checked)
    (matched : Internal.GroupMatches start placed slots checked)
    (decoded : Delta.decodePage limits.writer.packed limits.writer.leaf.page bound 0 placed.frame 0 = .ok slots) :
    Delta.readGroup limits.writer.packed limits.writer.leaf bound ordinal =
      .ok (slots.map (Option.map bound.binding.descriptor.decode)) ∧
    Delta.PageWire limits.writer.packed limits.writer.leaf.page bound 0 placed.frame slots :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.readGroup_exact read matched decoded

/-- Select the original checked frame and exact body witness by footer ordinal. -/
theorem GroupsWire.page_at {limits : Limits} {bound : Leaf.Bound} {stop ordinal start : Nat}
    {pages : List Internal.Placed} {groups : List (List (Option Int64))}
    (checked : GroupsWire limits bound stop ordinal start pages groups)
    {index : Nat} {placed : Internal.Placed} {slots : List (Option Int64)}
    (page : pages[index]? = some placed) (source : groups[index]? = some slots) :
    ∃ group,
      Delta.checkGroup limits.writer.leaf bound (ordinal + index) = .ok group ∧
      Internal.GroupMatches placed.start placed slots group ∧
      Delta.PageWire limits.writer.packed limits.writer.leaf.page bound 0 placed.frame slots :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.page_at checked page source

/-- Reading every original footer ordinal recovers the input groups with the
    exact checked scale and UTC/local annotation. -/
theorem emit_readback {limits : Limits} {input : Input} {wire : Bytes}
    (written : emit limits input = .ok wire) :
    ∃ plan bound,
      Leaf.openLeaf limits.writer.snapshot wire 1 = .ok bound ∧
      Internal.FileMatches limits input wire plan bound ∧
      GroupsWire limits bound plan.dataStop 0 4 plan.pages input.groups ∧
      ((List.range bound.snapshot.groupCount).mapM
        (Delta.readGroup limits.writer.packed limits.writer.leaf bound)) =
          .ok (input.groups.map (List.map (Option.map bound.binding.descriptor.decode))) :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.emit_readback written

end Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups

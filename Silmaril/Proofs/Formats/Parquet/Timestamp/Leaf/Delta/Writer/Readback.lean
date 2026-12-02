module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Defs
import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer

open Silmaril.Formats
open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf (openLeaf)
open Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer

theorem emit_fileWire {limits : Limits} {input : Input} {wire : Bytes}
    (written : emit limits input = .ok wire) : FileWire limits input wire := by
  unfold emit at written
  cases checked : Internal.emitChecked limits input with
  | error cause => simp [checked, Except.map] at written
  | ok output =>
    simp [checked, Except.map] at written
    exact written ▸ output.property

theorem readback {limits : Limits} {input : Input} {wire : Bytes}
    (good : FileWire limits input wire) :
    ∃ (plan : Internal.Plan) (bound : Leaf.Bound) (group : Leaf.Delta.CheckedGroup),
      openLeaf limits.snapshot wire 1 = .ok bound ∧
      Leaf.Delta.checkGroup limits.leaf bound 0 = .ok group ∧
      Internal.Matches limits input wire plan bound group ∧
      Leaf.Delta.readGroup limits.packed limits.leaf bound 0 =
        .ok (input.slots.map (Option.map bound.binding.descriptor.decode)) ∧
      Leaf.Delta.PageWire limits.packed limits.leaf.page bound 0 plan.frame input.slots := by
  obtain ⟨plan, bound, group, _, _, opened, checked, matching, decoded⟩ := good
  have ⟨_, _, _, _, _, _, _, _, _, _, _, codec, _, _, frames, _, _, _⟩ := matching
  refine ⟨plan, bound, group, opened, checked, matching, ?_, Leaf.Delta.decodePage_wire decoded⟩
  simp [Leaf.Delta.readGroup, checked, codec, frames, decoded, Bind.bind, Except.bind, Pure.pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer

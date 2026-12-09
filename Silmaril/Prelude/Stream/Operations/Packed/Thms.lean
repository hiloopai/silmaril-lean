module

public import Silmaril.Prelude.Stream.Operations.Packed.Defs
import Silmaril.Prelude.Stream.Operations.Thms
import Silmaril.Proofs.Prelude.Stream.Operations.Packed

public section

namespace Silmaril

open Streams

namespace KBits

theorem bitLen_readClipped (xs : KBits) (start count : Nat) :
    (xs.readClipped start count).bitLen = clippedCount xs.len start count := rfl

theorem toList_readClipped (xs : KBits) (start count : Nat) (h : xs.wf = true) :
    (xs.readClipped start count).toKBits.toList = ListOps.slice xs.toList start count :=
  Proofs.Prelude.Stream.Operations.Packed.KBits.toList_readClipped xs start count h

theorem valid_readClipped (xs : KBits) (start count : Nat) (h : xs.wf = true) :
    (xs.readClipped start count).valid = true :=
  Proofs.Prelude.Stream.Operations.Packed.KBits.valid_readClipped xs start count h

theorem toList_sliceClipped (xs : KBits) (start count : Nat) (h : xs.wf = true) :
    (xs.sliceClipped start count).toList = ListOps.slice xs.toList start count :=
  Proofs.Prelude.Stream.Operations.Packed.KBits.toList_sliceClipped xs start count h

theorem wf_sliceClipped (xs : KBits) (start count : Nat) (h : xs.wf = true) :
    (xs.sliceClipped start count).wf = true :=
  Proofs.Prelude.Stream.Operations.Packed.KBits.wf_sliceClipped xs start count h

theorem splitUnits_lengths (xs : KBits) :
    xs.splitUnits.1.len = splitLeftLength xs.len ∧
    xs.splitUnits.2.len = xs.len - splitLeftLength xs.len :=
  Proofs.Prelude.Stream.Operations.Packed.KBits.split_lengths xs

theorem toList_splitUnits (xs : KBits) (h : xs.wf = true) :
    (xs.splitUnits.1.toList, xs.splitUnits.2.toList) = ListOps.split xs.toList :=
  Proofs.Prelude.Stream.Operations.Packed.KBits.toList_split xs h

theorem splitUnits_reconstruct (xs : KBits) (h : xs.wf = true) :
    (xs.splitUnits.1 ++ xs.splitUnits.2).toList = xs.toList :=
  (congrArg (fun parts : List Bool × List Bool => parts.1 ++ parts.2)
    (toList_splitUnits xs h)).trans (ListOps.split_reconstruct _)

end KBits

namespace KBytes

theorem len_readClipped (xs : KBytes) (start count : Nat) :
    (xs.readClipped start count).len = clippedCount xs.len start count := rfl

theorem toList_readClipped (xs : KBytes) (start count : Nat) (h : xs.wf = true) :
    (xs.readClipped start count).toList = ListOps.slice xs.toList start count :=
  Proofs.Prelude.Stream.Operations.Packed.KBytes.toList_readClipped xs start count h

theorem toList_sliceClipped (xs : KBytes) (start count : Nat) (h : xs.wf = true) :
    (xs.sliceClipped start count).toList = ListOps.slice xs.toList start count :=
  Proofs.Prelude.Stream.Operations.Packed.KBytes.toList_sliceClipped xs start count h

theorem wf_sliceClipped (xs : KBytes) (start count : Nat) (h : xs.wf = true) :
    (xs.sliceClipped start count).wf = true :=
  Proofs.Prelude.Stream.Operations.Packed.KBytes.wf_sliceClipped xs start count h

theorem splitUnits_lengths (xs : KBytes) :
    xs.splitUnits.1.len = splitLeftLength xs.len ∧
    xs.splitUnits.2.len = xs.len - splitLeftLength xs.len :=
  Proofs.Prelude.Stream.Operations.Packed.KBytes.split_lengths xs

theorem toList_splitUnits (xs : KBytes) (h : xs.wf = true) :
    (xs.splitUnits.1.toList, xs.splitUnits.2.toList) = ListOps.split xs.toList :=
  Proofs.Prelude.Stream.Operations.Packed.KBytes.toList_split xs h

theorem splitUnits_reconstruct (xs : KBytes) (h : xs.wf = true) :
    (xs.splitUnits.1 ++ xs.splitUnits.2).toList = xs.toList :=
  (congrArg (fun parts : List UInt8 × List UInt8 => parts.1 ++ parts.2)
    (toList_splitUnits xs h)).trans (ListOps.split_reconstruct _)

end KBytes

end Silmaril

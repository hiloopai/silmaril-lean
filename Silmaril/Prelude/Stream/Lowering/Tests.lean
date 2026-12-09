module

import Silmaril.Prelude.Stream.Lowering.Thms
import Silmaril.Prelude.Stream.Finite.Padding.Thms
import Silmaril.Prelude.Bytes.Thms

/-! # Kernel regressions for carrier lowering -/

namespace Silmaril.Streams

open Silmaril StreamLowering

example : (toIndexed [true, false]).length = 2 ∧
    (toFiniteRaw [true, false]).get? 1 = some false ∧
    (toFiniteRaw [true, false]).get? 2 = none := by decide +kernel

example : (PaddedBytes.ofFinite (toFiniteValid [true, false, true])).bytes = [0xA0] ∧
    (PaddedBytes.ofFinite (toFiniteValid [true, false, true])).bitLength = 3 := by decide +kernel

private def pair : {t : KBytes // t.wf = true} :=
  ⟨.node 2 (.leaf 1 0x81) (.leaf 1 0x40), rfl⟩

example : (toBytes pair).get 0 = 0x81 ∧ (toBytes pair).get 1 = 0x40 ∧
    (toBytes pair).get 2 = 0 := by decide +kernel

example : (toBitRanges pair).get 0 16 = 0x8140 ∧ (toByteRanges pair).get 0 2 = 0x4081 ∧
    (toByteRanges pair).get 1 2 = 0x40 ∧ (toAlignedRanges pair).get 0 4 3 = 0 := by
  decide +kernel

example : (toUInt16s pair).get 0 = 0x8140 := by decide +kernel

-- The raw view continues to honor the root cache, even when the list is longer.
private def bad : KBytes := .node 1 (.leaf 1 0x81) (.leaf 1 0x40)

example : bad.toByteStream.get 1 = 0 ∧ bad.toList[1]? = some 0x40 := by decide +kernel
example : ¬ BytesLike.Representable bad := BytesLike.KBytes.not_representable_of_not_wf rfl

-- The lowering projection reduces to a closure on an arbitrary tree.
example (t : {t : KBytes // t.wf = true}) :
    (toBytes t).get = fun i => (t.val.get? i).getD 0 := rfl

example (t : {t : KBytes // t.wf = true}) :
    (toFiniteRaw t).bitLength = 8 * t.val.len := rfl

-- A shared tree with 2^(n+1) logical bytes. Well-formedness is built by proof.
private def repeatPair : Nat → {t : KBytes // t.wf = true}
  | 0 => pair
  | n + 1 =>
    let t := repeatPair n
    ⟨t.val ++ t.val, KBytes.wf_append t.property t.property⟩

set_option maxHeartbeats 20000 in
example : (toFiniteRaw (repeatPair 25)).bitLength = 2 ^ 29 := by decide +kernel

set_option maxHeartbeats 20000 in
example : (toBytes (repeatPair 25)).get (2 ^ 26 - 1) = 0x40 ∧
    (toBytes (repeatPair 25)).get (2 ^ 26) = 0 := by decide +kernel

private def bitRope : {t : KBits // t.wf = true} :=
  ⟨KBits.node 3 (.ofList [true]) (.ofList [false, true]), rfl⟩

example : (toFiniteValid bitRope).toList = [true, false, true] ∧
    (toBytes bitRope).get 0 = 0xA0 ∧ (toBits bitRope).get 3 = false := by decide +kernel

-- A single packed word starts at its MSB, while PackedNat.getByte starts at the low lane.
private def word : PackedNat 16 := PackedNat.ofNatWrap 0x8140

example : (toBytes word).get 0 = 0x81 ∧ word.getByte 0 = 0x40 ∧
    (toBitVecs word 16).get 0 = 0x8140#16 ∧ (toNatBlocks word).get 16 1 = 0 := by
  decide +kernel

example : (toBits (0#0)).get 0 = false ∧ (toFiniteRaw (0#0)).bitLength = 0 := by decide +kernel

end Silmaril.Streams

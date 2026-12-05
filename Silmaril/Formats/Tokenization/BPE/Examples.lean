module

import Silmaril.Formats.Tokenization.BPE.Thms
import all Silmaril.Formats.Tokenization.BPE.Defs

/-! # Synthetic checks for ordinary rank BPE -/

namespace Silmaril.Formats.Tokenization.BPE

private def smallRanks : RankLookup := fun bytes =>
  [([0x61], 10), ([0x62], 11), ([0x63], 12), ([0x61, 0x62], 5)].lookup bytes

private def competingRanks (bytes : Bytes) : Option UInt32 :=
  if bytes = [0x62, 0x63] then some 4 else smallRanks bytes

example : encodeMerges? (fun _ => some 0) [] = some [] ∧
    encodePiece? (fun _ => some 0) [] = some [] ∧
    decode? (fun _ => none) [] = some [] := by decide_cbv

example : encodeMerges? competingRanks [0x61, 0x62, 0x63] = some [10, 4] := by
  decide_cbv

-- The same mergeable spelling occurs at both adjacent positions.
example : let ranks : RankLookup := fun bytes => [([0x61], 10), ([0x61, 0x61], 5)].lookup bytes
    encodeMerges? ranks [0x61, 0x61, 0x61] = some [5, 10] := by decide_cbv

-- The first merge exposes a new candidate whose rank is lower still.
example : let ranks : RankLookup := fun bytes =>
    if bytes = [0x61, 0x62, 0x63] then some 3
    else if bytes = [0xff] then some 13 else competingRanks bytes
  encodeMerges? ranks [0x61, 0x62, 0x63, 0xff] = some [3, 13] := by decide_cbv

example : encodeMerges? smallRanks [0xff] = none ∧ encodePiece? smallRanks [0xff] = none := by
  decide_cbv

-- The whole-piece shortcut can succeed with neither a pair candidate nor singleton coverage.
example : let ranks : RankLookup := fun bytes => [([0x61, 0x62, 0xff], 21)].lookup bytes
    encodePiece? ranks [0x61, 0x62, 0xff] = some [21] ∧
    encodeMerges? ranks [0x61, 0x62, 0xff] = none := by decide_cbv

example : let ranks : RankLookup := fun bytes =>
    if bytes = [0x62, 0x63] then some 0xffffffff else smallRanks bytes
  encodeMerges? ranks [0x62, 0x63] = some [11, 12] ∧
    encodePiece? ranks [0x62, 0x63] = some [0xffffffff] := by decide_cbv

example : let spellings : ByteLookup := fun rank => [(10, [0x61]), (4, [0x62, 0x63])].lookup rank
    (encodePiece? competingRanks [0x61, 0x62, 0x63]).bind (decode? spellings) =
      some [0x61, 0x62, 0x63] ∧ decode? spellings [10, 99] = none := by decide_cbv

-- Preserving every existing lookup hit does not preserve the deterministic encoding.
example : (∀ bytes rank, smallRanks bytes = some rank → competingRanks bytes = some rank) ∧
    encodePiece? smallRanks [0x61, 0x62, 0x63] = some [5, 12] ∧
    encodePiece? competingRanks [0x61, 0x62, 0x63] = some [10, 4] := by
  refine ⟨?_, by decide_cbv, by decide_cbv⟩
  intro bytes rank hit
  by_cases eq : bytes = [0x62, 0x63]
  · subst bytes
    cases hit
  · simpa [competingRanks, eq] using hit

end Silmaril.Formats.Tokenization.BPE

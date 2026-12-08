module

public import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Defs
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

/-! The scanner `Internal.scanFrameWork` on a framed block-header chain
computes exactly `chargeChain`, and succeeds exactly when that charge fits. -/

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.FrameWork

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Formats.Arrow.BodyCompression.Internal
open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CheckedFrame

/-- Componentwise order of charges. -/
private def Le (a b : FrameWork) : Prop :=
  a.blocks ≤ b.blocks ∧ a.history ≤ b.history ∧ a.entropy ≤ b.entropy

private theorem le_refl (a : FrameWork) : Le a a := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem le_trans {a b c : FrameWork} (ab : Le a b) (bc : Le b c) : Le a c :=
  ⟨Nat.le_trans ab.1 bc.1, Nat.le_trans ab.2.1 bc.2.1, Nat.le_trans ab.2.2 bc.2.2⟩

private theorem fits_of_le {limits : BodyCompression.Limits} {a b : FrameWork} (le : Le a b)
    (fits : b.Fits limits) : a.Fits limits :=
  ⟨Nat.le_trans le.1 fits.1, Nat.le_trans le.2.1 fits.2.1, Nat.le_trans le.2.2 fits.2.2⟩

private theorem le_chargeBlock (limits : BodyCompression.Limits) (header : Header)
    (declared retained : Nat)
    (block : BlockHeader) (work : FrameWork) :
    Le work (chargeBlock limits header declared retained block work) := by
  simp only [Le, chargeBlock]
  omega

private theorem le_chargeChain (limits : BodyCompression.Limits) (header : Header)
    (declared : Nat) :
    ∀ (blocks : List BlockHeader) (retained : Nat) (work : FrameWork),
      Le work (chargeChain limits header declared blocks retained work)
  | [], _, work => le_refl work
  | block :: blocks, retained, work => by
    simp only [chargeChain]
    split
    · exact le_chargeBlock limits header declared retained block work
    · exact le_trans (le_chargeBlock limits header declared retained block work)
        (le_chargeChain limits header declared blocks _ _)

private theorem get_window {body : KBytes} (source : body.wf = true) {offset : Nat}
    {bytes : List UInt8} (window : (body.toList.drop offset).take bytes.length = bytes)
    {index : Nat} (inside : index < bytes.length) :
    body.get? (offset + index) = bytes[index]? := by
  rw [KBytes.get?_eq body source, ← window, List.getElem?_take_of_lt inside,
    List.getElem?_drop]

private theorem window_drop {body : KBytes} {offset : Nat} {bytes : List UInt8}
    (window : (body.toList.drop offset).take bytes.length = bytes) (extent : Nat) :
    (body.toList.drop (offset + extent)).take (bytes.drop extent).length =
      bytes.drop extent := by
  conv => rhs; rw [← window]
  rw [List.drop_take, List.drop_drop, List.length_drop, ← window, List.length_take]

private theorem extent_eq (block : BlockHeader) :
    3 + (if (block.kind == 1) = true then 1 else block.size) = blockExtent block := by
  simp [blockExtent]

/-- On a chain of the relation whose charge fits, the scanner returns exactly
the declarative charge. -/
theorem scan_ok {limits : BodyCompression.Limits} {body : KBytes} {header : Header} {declared : Nat}
    (source : body.wf = true) :
    ∀ {bytes : List UInt8} {blocks : List BlockHeader}, HeaderChain header bytes blocks →
      ∀ {offset retained : Nat} {work : FrameWork},
        (body.toList.drop offset).take bytes.length = bytes →
        (chargeChain limits header declared blocks retained work).Fits limits →
        scanFrameWork limits body header declared offset bytes.length retained work =
          .ok (chargeChain limits header declared blocks retained work) := by
  intro bytes blocks chain
  induction chain with
  | @last first second third rest isLast charged fits =>
    intro offset retained work window total
    have g0 := get_window source window (index := 0) (by simp)
    have g1 := get_window source window (index := 1) (by simp)
    have g2 := get_window source window (index := 2) (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at g0 g1 g2
    simp only [chargeChain, isLast, ite_true, chargeBlock, entropyCharge] at total ⊢
    obtain ⟨blocksFit, historyFit, entropyFit⟩ := total
    obtain ⟨sizeFits, notReserved⟩ := charged
    simp only [blockExtent, List.length_cons] at fits
    have three : ¬ rest.length + 1 + 1 + 1 < 3 := by omega
    rw [scanFrameWork]
    by_cases k2 : (BlockHeader.ofBytes first second third).kind = 2
    · simp [k2] at fits historyFit entropyFit blocksFit
      have hb : ¬ limits.blocks < work.blocks + 1 := by omega
      have hs : ¬ blockMaximum header < (BlockHeader.ofBytes first second third).size := by omega
      have hx : ¬ rest.length + 1 + 1 + 1 < 3 + (BlockHeader.ofBytes first second third).size := by
        omega
      have hh : ¬ limits.historyWork < work.history + 5 * retained := by omega
      simp [g0, g1, g2, three, k2, isLast, hb, hs, hx, hh, Nat.add_assoc, bind, Except.bind, pure,
        Except.pure]
      omega
    · simp [k2] at historyFit entropyFit blocksFit
      have hb : ¬ limits.blocks < work.blocks + 1 := by omega
      have hs : ¬ blockMaximum header < (BlockHeader.ofBytes first second third).size := by omega
      have hh : ¬ limits.historyWork < work.history + 2 * retained := by omega
      by_cases k1 : (BlockHeader.ofBytes first second third).kind = 1
      · simp [k1] at fits
        have hx : ¬ rest.length + 1 + 1 + 1 < 3 + 1 := by omega
        simp [g0, g1, g2, three, k1, isLast, hb, hs, hx, hh, entropyFit, bind, Except.bind,
          pure, Except.pure]
      · simp [k1] at fits
        have hx : ¬ rest.length + 1 + 1 + 1 <
            3 + (BlockHeader.ofBytes first second third).size := by
          omega
        simp [g0, g1, g2, three, k2, k1, notReserved, isLast, hb, hs, hx, hh, entropyFit, bind,
          Except.bind, pure, Except.pure]
  | @next first second third rest tail notLast charged fits restChain ih =>
    intro offset retained work window total
    have g0 := get_window source window (index := 0) (by simp)
    have g1 := get_window source window (index := 1) (by simp)
    have g2 := get_window source window (index := 2) (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at g0 g1 g2
    have first' := fits_of_le (le_chargeChain limits header declared tail _ _)
      (by simpa only [chargeChain, notLast, Bool.false_eq_true, ite_false] using total)
    have recursive := ih (offset := offset + blockExtent (BlockHeader.ofBytes first second third))
      (retained := nextRetained header declared retained (BlockHeader.ofBytes first second third))
      (work := chargeBlock limits header declared retained (BlockHeader.ofBytes first second third)
        work) (window_drop window _)
      (by simpa only [chargeChain, notLast, Bool.false_eq_true, ite_false] using total)
    simp only [chargeChain, notLast, Bool.false_eq_true, ite_false]
    obtain ⟨blocksFit, historyFit, entropyFit⟩ := first'
    simp only [chargeBlock, entropyCharge] at blocksFit historyFit entropyFit recursive
    obtain ⟨sizeFits, notReserved⟩ := charged
    simp only [blockExtent, List.length_cons] at fits recursive
    have three : ¬ rest.length + 1 + 1 + 1 < 3 := by omega
    rw [List.length_drop] at recursive
    rw [scanFrameWork]
    by_cases k2 : (BlockHeader.ofBytes first second third).kind = 2
    · simp [k2] at fits historyFit entropyFit blocksFit recursive
      have hb : ¬ limits.blocks < work.blocks + 1 := by omega
      have hs : ¬ blockMaximum header < (BlockHeader.ofBytes first second third).size := by omega
      have hx : ¬ rest.length + 1 + 1 + 1 < 3 + (BlockHeader.ofBytes first second third).size := by
        omega
      have hh : ¬ limits.historyWork < work.history + 5 * retained := by omega
      have he : ¬ limits.entropyWork < work.entropy + (65536 +
        ((Sequences.blockLimits header limits.commandsPerBlock declared).execution.capacity +
        (Sequences.blockLimits header limits.commandsPerBlock declared).sequences.sequences)) := by
        omega
      simp [g0, g1, g2, three, k2, notLast, hb, hs, hx, hh, he, Nat.add_assoc]
      simpa [nextRetained, chargeBlock, entropyCharge, k2, Nat.add_assoc] using recursive
    · simp [k2] at historyFit entropyFit blocksFit recursive
      have hb : ¬ limits.blocks < work.blocks + 1 := by omega
      have hs : ¬ blockMaximum header < (BlockHeader.ofBytes first second third).size := by omega
      have hh : ¬ limits.historyWork < work.history + 2 * retained := by omega
      have he : ¬ limits.entropyWork < work.entropy := by omega
      by_cases k1 : (BlockHeader.ofBytes first second third).kind = 1
      · simp [k1] at fits recursive
        have hx : ¬ rest.length + 1 + 1 + 1 < 3 + 1 := by omega
        simp [g0, g1, g2, three, k1, notLast, hb, hs, hx, hh, he]
        simpa [nextRetained, chargeBlock, entropyCharge, k2, k1] using recursive
      · simp [k1] at fits recursive
        have hx : ¬ rest.length + 1 + 1 + 1 <
            3 + (BlockHeader.ofBytes first second third).size := by
          omega
        simp [g0, g1, g2, three, k2, k1, notReserved, notLast, hb, hs, hx, hh, he]
        simpa [nextRetained, chargeBlock, entropyCharge, k2, k1] using recursive

/-- One step of the scanner on a chain head: the three budget checks in order,
then the result for a last block or the scan of the rest. -/
private theorem scan_unfold {limits : BodyCompression.Limits} {body : KBytes} {header : Header}
    {declared : Nat} (source : body.wf = true) {first second third : UInt8}
    {rest : List UInt8} {offset retained : Nat} {work : FrameWork}
    (charged : BlockCharged header (BlockHeader.ofBytes first second third))
    (fits : blockExtent (BlockHeader.ofBytes first second third) ≤
      (first :: second :: third :: rest).length)
    (window : (body.toList.drop offset).take (first :: second :: third :: rest).length =
      first :: second :: third :: rest) :
    let block := BlockHeader.ofBytes first second third
    let charged := chargeBlock limits header declared retained block work
    scanFrameWork limits body header declared offset (first :: second :: third :: rest).length
        retained work =
      if limits.blocks < charged.blocks then .error (.blockLimit charged.blocks limits.blocks)
      else if limits.historyWork < charged.history then
        .error (.historyWorkLimit charged.history limits.historyWork)
      else if limits.entropyWork < charged.entropy then
        .error (.entropyWorkLimit charged.entropy limits.entropyWork)
      else if block.last then .ok charged
      else scanFrameWork limits body header declared (offset + blockExtent block)
        ((first :: second :: third :: rest).drop (blockExtent block)).length
        (nextRetained header declared retained block) charged := by
  intro block charged'
  have g0 := get_window source window (index := 0) (by simp)
  have g1 := get_window source window (index := 1) (by simp)
  have g2 := get_window source window (index := 2) (by simp)
  simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at g0 g1 g2
  obtain ⟨sizeFits, notReserved⟩ := charged
  simp only [blockExtent, List.length_cons] at fits
  have three : ¬ rest.length + 1 + 1 + 1 < 3 := by omega
  have hs : ¬ blockMaximum header < (BlockHeader.ofBytes first second third).size := by omega
  rw [scanFrameWork]
  simp only [charged', block, chargeBlock, entropyCharge, blockExtent, nextRetained,
    List.length_drop, List.length_cons]
  by_cases k2 : (BlockHeader.ofBytes first second third).kind = 2
  · simp [k2] at fits
    have hx : ¬ rest.length + 1 + 1 + 1 < 3 + (BlockHeader.ofBytes first second third).size := by
      omega
    simp [g0, g1, g2, three, k2, hs, hx, Nat.add_assoc, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
  · by_cases k1 : (BlockHeader.ofBytes first second third).kind = 1
    · simp [k1] at fits
      have hx : ¬ rest.length + 1 + 1 + 1 < 3 + 1 := by omega
      simp [g0, g1, g2, three, k1, hs, hx, bind, Except.bind, pure, Except.pure, throw,
        throwThe, MonadExceptOf.throw]
    · simp [k1] at fits
      have hx : ¬ rest.length + 1 + 1 + 1 < 3 + (BlockHeader.ofBytes first second third).size := by
        omega
      simp [g0, g1, g2, three, k2, k1, notReserved, hs, hx, bind, Except.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]

/-- Conversely, a successful scan of a chain of the relation is the
declarative charge, and that charge fits. -/
theorem scan_result {limits : BodyCompression.Limits} {body : KBytes} {header : Header}
    {declared : Nat} (source : body.wf = true) :
    ∀ {bytes : List UInt8} {blocks : List BlockHeader}, HeaderChain header bytes blocks →
      ∀ {offset retained : Nat} {work result : FrameWork},
        (body.toList.drop offset).take bytes.length = bytes →
        scanFrameWork limits body header declared offset bytes.length retained work =
          .ok result →
        (chargeChain limits header declared blocks retained work).Fits limits ∧
          result = chargeChain limits header declared blocks retained work := by
  intro bytes blocks chain
  induction chain with
  | @last first second third rest isLast charged fits =>
    intro offset retained work result window ok
    rw [scan_unfold source charged fits window] at ok
    simp only [isLast, ite_true] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    rename_i hb hh he
    cases ok
    simp only [chargeChain, isLast, ite_true]
    exact ⟨⟨Nat.le_of_not_gt hb, Nat.le_of_not_gt hh, Nat.le_of_not_gt he⟩, trivial⟩
  | @next first second third rest tail notLast charged fits restChain ih =>
    intro offset retained work result window ok
    rw [scan_unfold source charged fits window] at ok
    simp only [notLast, Bool.false_eq_true, ite_false] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    simp only [chargeChain, notLast, Bool.false_eq_true, ite_false]
    exact ih (window_drop window _) ok

/-- On a chain of the relation, the scanner succeeds exactly when the
declarative charge fits, and then returns that charge. -/
theorem scan_iff {limits : BodyCompression.Limits} {body : KBytes} {header : Header}
    {declared : Nat} (source : body.wf = true) {bytes : List UInt8} {blocks : List BlockHeader}
    (chain : HeaderChain header bytes blocks) {offset retained : Nat} {work result : FrameWork}
    (window : (body.toList.drop offset).take bytes.length = bytes) :
    scanFrameWork limits body header declared offset bytes.length retained work = .ok result ↔
      (chargeChain limits header declared blocks retained work).Fits limits ∧
        result = chargeChain limits header declared blocks retained work := by
  constructor
  · exact scan_result source chain window
  · rintro ⟨fits, rfl⟩
    exact scan_ok source chain window fits

/-! ## Chains of the frame relation -/

private theorem payload_extent {kind size : Nat} {body out : List UInt8}
    (wire : CheckedFrame.PayloadWire kind size body out) (plain : kind ≠ 2) :
    kind ≠ 3 ∧ (if kind = 1 then 1 else size) = body.length := by
  cases wire with
  | raw data => simp
  | rle count byte => simp
  | compressed => exact absurd rfl plain

private theorem block_header {profile : Huffman.TreeDescription.Limits} {header : Header}
    {commands remaining : Nat} {prior : CompressedBlock.Huffman.State profile}
    {input : List UInt8} {result : Huffman.BlockResult profile}
    (wire : Huffman.BlockWire header commands remaining prior input result) :
    ∃ first second third tail, input = first :: second :: third :: tail ∧
      BlockCharged header (BlockHeader.ofBytes first second third) ∧
      blockExtent (BlockHeader.ofBytes first second third) ≤ input.length ∧
      input.drop (blockExtent (BlockHeader.ofBytes first second third)) = result.rest ∧
      (BlockHeader.ofBytes first second third).last = result.last := by
  cases wire with
  | @plain first second third body out rest last kind checked budget =>
    obtain ⟨a, b, c, payload, shape, isLast, sizeBound, _, payloadWire⟩ := checked
    simp only [List.cons.injEq] at shape
    obtain ⟨rfl, rfl, rfl, rfl⟩ := shape
    obtain ⟨notReserved, bodyLength⟩ := payload_extent payloadWire kind
    have extent : blockExtent (BlockHeader.ofBytes first second third) = 3 + payload.length := by
      simp only [blockExtent, bodyLength]
    refine ⟨first, second, third, payload ++ rest, rfl, ⟨sizeBound, notReserved⟩, ?_, ?_,
      isLast.symm⟩
    · rw [extent]; simp; omega
    · rw [extent, show 3 + payload.length = payload.length + 1 + 1 + 1 by omega]
      simp
  | @compressed first second third body rest decoded kind size bound _ _ =>
    have extent : blockExtent (BlockHeader.ofBytes first second third) = 3 + body.length := by
      simp [blockExtent, kind, size]
    refine ⟨first, second, third, body ++ rest, rfl, ⟨size ▸ bound, by omega⟩, ?_, ?_, rfl⟩
    · rw [extent]; simp; omega
    · rw [extent, show 3 + body.length = body.length + 1 + 1 + 1 by omega]
      simp

/-- Every block chain of the dictionary-free Huffman frame relation is a
framed block-header chain: raw, RLE and compressed blocks up to the last. -/
theorem headerChain_of_blocksWire {profile : Huffman.TreeDescription.Limits} {header : Header}
    {commands : Nat} :
    ∀ {remaining : Nat} {prior : CompressedBlock.Huffman.State profile} {input : List UInt8}
      {chunks : List (List UInt8)} {trailer : List UInt8}
      {final : CompressedBlock.Huffman.State profile},
      Huffman.BlocksWire header commands remaining prior input chunks trailer final →
      ∃ blocks, HeaderChain header input blocks
  | _, _, _, _, _, _, .last block isLast => by
    obtain ⟨first, second, third, tail, rfl, charged, fits, _, last⟩ := block_header block
    exact ⟨_, .last (last.trans isLast) charged fits⟩
  | _, _, _, _, _, _, .next block notLast rest => by
    obtain ⟨first, second, third, tail, rfl, charged, fits, dropped, last⟩ := block_header block
    obtain ⟨blocks, chain⟩ := headerChain_of_blocksWire rest
    exact ⟨_, .next (last.trans notLast) charged fits (dropped ▸ chain)⟩

/-- Every frame of the relation carries a framed block-header chain after its
header. -/
theorem frameWire_headerChain {limits : Huffman.Limits} {input output : List UInt8}
    {header : Header} (wire : Huffman.FrameWire limits input output header) :
    ∃ frameData blocks headers, input = magic ++ frameData ∧
      parseHeader frameData = some (header, blocks) ∧ HeaderChain header blocks headers := by
  obtain ⟨frameData, blocks, _, _, _, rfl, parsed, _, chain, _⟩ := wire
  obtain ⟨headers, headerChain⟩ := headerChain_of_blocksWire chain
  exact ⟨frameData, blocks, headers, rfl, parsed, headerChain⟩

end Silmaril.Proofs.Formats.Arrow.BodyCompression.FrameWork

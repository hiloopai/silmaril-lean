module

public import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.FrameWork
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

/-! `Internal.measureFrameWork` over a buffer's plans computes exactly the
declarative `PlansCharge`, and succeeds exactly when it fits. -/

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.MeasureFrameWork

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Formats.Arrow.BodyCompression.Internal
open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CheckedFrame
open Silmaril.Proofs.Formats.Arrow.BodyCompression.FrameWork (Le le_trans fits_of_le le_refl
  le_chargeChain scan_iff scan_ok frameWire_headerChain)

/-! ## The frame header is read from exactly its bytes -/

private def headerOf (fhd : UInt8) (wd : Option UInt8) (r1 : List UInt8) : Header :=
  let d := fhd.toNat
  let single := d / 32 % 2 = 1
  let didSize := didFieldSize (d % 4)
  let fcsSize := fcsFieldSize (d / 64) single
  let fcsRaw := Xxh64.leNat ((r1.drop didSize).take fcsSize)
  let fcs : Option Nat :=
    if fcsSize = 0 then none else if fcsSize = 2 then some (fcsRaw + 256) else some fcsRaw
  ⟨match wd with | some w => windowSize w | none => fcs.getD 0, single, d / 4 % 2 = 1,
    Xxh64.leNat (r1.take didSize), fcs⟩

private def fieldsSize (fhd : UInt8) : Nat :=
  didFieldSize (fhd.toNat % 4) + fcsFieldSize (fhd.toNat / 64) (fhd.toNat / 32 % 2 = 1)

private theorem parseHeader_single {fhd : UInt8} {rest : List UInt8}
    (reserved : ¬ fhd.toNat / 8 % 2 = 1) (single : fhd.toNat / 32 % 2 = 1) :
    parseHeader (fhd :: rest) =
      if rest.length < fieldsSize fhd then none
      else some (headerOf fhd none rest, rest.drop (fieldsSize fhd)) := by
  simp [parseHeader, reserved, single, headerOf, fieldsSize, List.drop_drop]

private theorem parseHeader_double {fhd w : UInt8} {rest : List UInt8}
    (reserved : ¬ fhd.toNat / 8 % 2 = 1) (single : ¬ fhd.toNat / 32 % 2 = 1) :
    parseHeader (fhd :: w :: rest) =
      if rest.length < fieldsSize fhd then none
      else some (headerOf fhd (some w) rest, rest.drop (fieldsSize fhd)) := by
  simp [parseHeader, reserved, single, headerOf, fieldsSize, List.drop_drop]

private theorem parseHeader_short {fhd : UInt8} (single : ¬ fhd.toNat / 32 % 2 = 1) :
    parseHeader [fhd] = none := by
  simp [parseHeader, single]

private theorem headerOf_take {fhd : UInt8} {wd : Option UInt8} {rest : List UInt8} :
    headerOf fhd wd (rest.take (fieldsSize fhd)) = headerOf fhd wd rest := by
  simp only [headerOf, fieldsSize, List.take_take, List.drop_take]
  congr 3 <;> simp

/-- The number of frame-header bytes after the magic number, from the
descriptor byte. -/
def headerLength (fhd : UInt8) : Nat :=
  1 + (if fhd.toNat / 32 % 2 = 1 then 0 else 1) + fieldsSize fhd

/-- A successful header parse reads exactly its first `headerLength` bytes. -/
theorem parseHeader_prefix {fhd : UInt8} {rest : List UInt8} {header : Header}
    {blocks : List UInt8} (parsed : parseHeader (fhd :: rest) = some (header, blocks)) :
    (fhd :: rest) = (fhd :: rest).take (headerLength fhd) ++ blocks ∧
      parseHeader ((fhd :: rest).take (headerLength fhd)) = some (header, []) := by
  by_cases reserved : fhd.toNat / 8 % 2 = 1
  · simp [parseHeader, reserved] at parsed
  by_cases single : fhd.toNat / 32 % 2 = 1
  · rw [parseHeader_single reserved single] at parsed
    split at parsed
    · cases parsed
    rename_i enough
    simp only [Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    have len : headerLength fhd = fieldsSize fhd + 1 := by
      simp only [headerLength, single, ite_true]; omega
    have takeLength : (rest.take (fieldsSize fhd)).length = fieldsSize fhd := by
      simp only [List.length_take]; omega
    rw [len, List.take_succ_cons, parseHeader_single reserved single, takeLength,
      headerOf_take, List.drop_take_self]
    exact ⟨by simp, by simp⟩
  · cases rest with
    | nil => rw [parseHeader_short single] at parsed; cases parsed
    | cons w rest =>
      rw [parseHeader_double reserved single] at parsed
      split at parsed
      · cases parsed
      rename_i enough
      simp only [Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      have len : headerLength fhd = fieldsSize fhd + 1 + 1 := by
        simp only [headerLength, single, ite_false]; omega
      have takeLength : (rest.take (fieldsSize fhd)).length = fieldsSize fhd := by
        simp only [List.length_take]; omega
      rw [len, List.take_succ_cons, List.take_succ_cons, parseHeader_double reserved single,
        takeLength, headerOf_take, List.drop_take_self]
      exact ⟨by simp, by simp⟩

/-! ## The plan loop -/

/-- The loop step of `measureFrameWork`, as written there. -/
private def stepPlan (limits : BodyCompression.Limits) (body : KBytes) (plan : BufferPlan)
    (work : FrameWork) : Except BodyCompression.Error (ForInStep FrameWork) :=
  match plan.encoding with
  | .zstd declared =>
    if (payloadSpan plan.wire).offset + (payloadSpan plan.wire).length ≤ body.len then
      match CheckedFrame.Internal.openFrame
          (zstdLimits limits (payloadSpan plan.wire).length declared).frame
          (framePrefix body plan.wire) with
      | .ok (_, header, suffix) => do
        let next ← scanFrameWork limits body header declared
          ((payloadSpan plan.wire).offset + ((framePrefix body plan.wire).length - suffix.length))
          ((payloadSpan plan.wire).length - ((framePrefix body plan.wire).length - suffix.length))
          0 work
        pure (.yield next)
      | _ => pure (.yield work)
    else pure (.yield work)
  | _ => pure (.yield work)

private theorem measure_eq (limits : BodyCompression.Limits) (body : KBytes)
    (plans : List BufferPlan) :
    measureFrameWork limits body plans = forIn plans {} (stepPlan limits body) >>= pure := rfl

/-! ## One ZSTD plan of the relation -/

private theorem byte_eq {body : KBytes} (source : body.wf = true) {index : Nat}
    (inside : index < body.len) {value : UInt8} (at_ : body.toList[index]? = some value) :
    body.byte index = value.toNat := by
  have read := KBytes.read_eq body index 1 source (by omega)
  simp only [KBytes.byte, read]
  have taken : (body.toList.drop index).take 1 = [value] := by
    rw [List.take_one, List.head?_drop, at_]; rfl
  rw [taken]
  simp [KBytes.leVal]

/-- The payload of a buffer of the relation, as a list, in a well-formed body. -/
private theorem payload_list {body : KBytes} (source : body.wf = true) {wire : Buffer}
    (inside : wire.offset + wire.length ≤ body.len) (long : 8 ≤ wire.length) :
    (payload body wire).toList = (body.toList.drop (wire.offset + 8)).take (wire.length - 8) := by
  simp only [payload, payloadSpan]
  exact KBytes.toList_slice _ _ _ source (by omega)

/-- For a ZSTD frame in the payload, the bounded prefix is the magic number
and exactly the frame-header bytes. -/
private theorem framePrefix_eq {body : KBytes} (source : body.wf = true) {wire : Buffer}
    (inside : wire.offset + wire.length ≤ body.len) (long : 8 ≤ wire.length)
    {fhd : UInt8} {rest : List UInt8}
    (payloadEq : (payload body wire).toList = magic ++ fhd :: rest) :
    framePrefix body wire = magic ++ (fhd :: rest).take (headerLength fhd) := by
  have listEq := payload_list source inside long
  rw [payloadEq] at listEq
  have spanLength : (payloadSpan wire).length = 4 + 1 + rest.length := by
    have := congrArg List.length listEq
    simp only [List.length_append, List.length_cons, List.length_take, List.length_drop,
      KBytes.length_toList _ source] at this
    simp only [payloadSpan, magic, List.length_cons, List.length_nil] at this ⊢
    omega
  have flags : body.byte ((payloadSpan wire).offset + 4) = fhd.toNat := by
    apply byte_eq source (by simp only [payloadSpan] at spanLength ⊢; omega)
    have := congrArg (·[4]?) listEq
    simp only [magic, List.cons_append, List.getElem?_cons_succ, List.nil_append,
      List.getElem?_cons_zero] at this
    rw [List.getElem?_take_of_lt (by simp only [payloadSpan] at spanLength; omega),
      List.getElem?_drop] at this
    simpa [payloadSpan, Nat.add_assoc] using this.symm
  have headerBytes : frameHeaderLength body wire = 4 + headerLength fhd := by
    have notShort : ¬ (payloadSpan wire).length ≤ 4 := by omega
    simp only [frameHeaderLength, flags, headerLength, fieldsSize, notShort, ite_false]
    split <;> simp_all <;> omega
  simp only [framePrefix, headerBytes]
  rw [KBytes.toList_slice _ _ _ source (by simp only [payloadSpan] at spanLength ⊢; omega)]
  have whole : (body.toList.drop (payloadSpan wire).offset).take (payloadSpan wire).length =
      magic ++ fhd :: rest := by
    simpa [payloadSpan] using listEq.symm
  rw [Nat.min_comm, ← List.take_take, whole,
    show 4 + headerLength fhd = headerLength fhd + 1 + 1 + 1 + 1 by omega]
  simp [magic]

private theorem openFrame_prefix {frameLimits : CheckedFrame.Limits} {headerBytes : List UInt8}
    {header : Header} (parsed : parseHeader headerBytes = some (header, []))
    (noDictionary : header.dictionaryId = 0)
    (inputBound : (magic ++ headerBytes).length ≤ frameLimits.input)
    (windowBound : header.windowSize ≤ frameLimits.window) :
    CheckedFrame.Internal.openFrame frameLimits (magic ++ headerBytes) =
      .ok ((magic ++ headerBytes).length, header, []) := by
  have take :
      CheckedFrame.Internal.takeExact 4 (magic ++ headerBytes) = .ok (magic, headerBytes) := by
    simp [CheckedFrame.Internal.takeExact, List.splitAt_eq, magic]
  unfold CheckedFrame.Internal.openFrame
  rw [ite_eq_right (by omega)]
  simp [take, parsed, noDictionary, Nat.not_lt.mpr windowBound, bind, Except.bind, pure,
    Except.pure]

/-- For a ZSTD plan whose payload is a frame, the loop step opens the frame's
own header from the bounded prefix and scans exactly its block bytes. -/
private theorem step_frame {limits : BodyCompression.Limits} {body : KBytes}
    (source : body.wf = true) {plan : BufferPlan} {declared : Nat}
    (encoding : plan.encoding = .zstd declared)
    (inside : plan.wire.offset + plan.wire.length ≤ body.len) (long : 8 ≤ plan.wire.length)
    {frameData blocks : List UInt8} {header : Header}
    (payloadEq : (payload body plan.wire).toList = magic ++ frameData)
    (parsed : parseHeader frameData = some (header, blocks))
    (noDictionary : header.dictionaryId = 0) (windowBound : header.windowSize ≤ limits.zstdWindow)
    (work : FrameWork) :
    let offset := (payloadSpan plan.wire).offset + (4 + (frameData.length - blocks.length))
    stepPlan limits body plan work =
        (scanFrameWork limits body header declared offset blocks.length 0 work).map .yield ∧
      (body.toList.drop offset).take blocks.length = blocks := by
  intro offset
  cases frameData with
  | nil => simp [parseHeader] at parsed
  | cons fhd rest =>
    obtain ⟨split, prefixParsed⟩ := parseHeader_prefix parsed
    have prefixEq := framePrefix_eq source inside long payloadEq
    have listEq := payload_list source inside long
    rw [payloadEq] at listEq
    have total : (payloadSpan plan.wire).length = 4 + (fhd :: rest).length := by
      have := congrArg List.length listEq
      simp only [List.length_append, List.length_take, List.length_drop,
        KBytes.length_toList _ source, magic, List.length_cons, List.length_nil] at this ⊢
      simp only [payloadSpan]
      omega
    have prefixLength : ((fhd :: rest).take (headerLength fhd)).length =
        (fhd :: rest).length - blocks.length := by
      have := congrArg List.length split
      simp only [List.length_append] at this
      omega
    have opened := openFrame_prefix (frameLimits :=
        (zstdLimits limits (payloadSpan plan.wire).length declared).frame) prefixParsed
      noDictionary (by
        show (magic ++ _).length ≤ (payloadSpan plan.wire).length
        have magicLength : magic.length = 4 := rfl
        simp only [List.length_append, prefixLength, magicLength, total]
        omega)
      windowBound
    have spanInside :
        (payloadSpan plan.wire).offset + (payloadSpan plan.wire).length ≤ body.len := by
      simp only [payloadSpan]; omega
    have consumed :
        (magic ++ (fhd :: rest).take (headerLength fhd)).length - ([] : List UInt8).length =
        4 + ((fhd :: rest).length - blocks.length) := by
      simp [prefixLength, magic]
      omega
    have remaining : (payloadSpan plan.wire).length - (4 + ((fhd :: rest).length - blocks.length)) =
        blocks.length := by
      have := congrArg List.length split
      simp only [List.length_append] at this
      omega
    refine ⟨?_, ?_⟩
    · simp only [stepPlan, encoding, spanInside, ite_true, prefixEq, opened, consumed, remaining]
      cases scanFrameWork limits body header declared offset blocks.length 0 work <;> rfl
    · have whole : (body.toList.drop (payloadSpan plan.wire).offset).take
          (payloadSpan plan.wire).length =
            magic ++ (fhd :: rest).take (headerLength fhd) ++ blocks := by
        rw [List.append_assoc, ← split]
        simpa [payloadSpan] using listEq.symm
      have dropped := congrArg (List.drop (4 + ((fhd :: rest).length - blocks.length))) whole
      rw [List.drop_take, remaining, List.drop_drop,
        List.drop_left' (by simp [magic, prefixLength]; omega)] at dropped
      simpa [offset, Nat.add_comm] using dropped

/-! ## The plan traversal -/

private theorem step_other {limits : BodyCompression.Limits} {body : KBytes} {plan : BufferPlan}
    (other : ∀ declared, plan.encoding ≠ .zstd declared) (work : FrameWork) :
    stepPlan limits body plan work = .ok (.yield work) := by
  unfold stepPlan
  split
  · rename_i declared encoding
    exact absurd encoding (other declared)
  · rfl

private theorem le_plansCharge {limits : BodyCompression.Limits} {body : KBytes} :
    ∀ {plans : List BufferPlan} {work final : FrameWork},
      PlansCharge limits body plans work final → Le work final
  | _, _, _, .nil work => le_refl work
  | _, _, _, .other _ rest => le_plansCharge rest
  | _, _, _, .frame _ _ _ _ rest =>
    le_trans (le_chargeChain _ _ _ _ _ _) (le_plansCharge rest)

/-- What the traversal needs of each ZSTD plan, all supplied by
`BuffersWire`. -/
private def FrameFacts (limits : BodyCompression.Limits) (body : KBytes) (plan : BufferPlan) :
    Prop :=
  ∀ declared, plan.encoding = .zstd declared →
    plan.wire.offset + plan.wire.length ≤ body.len ∧ 8 ≤ plan.wire.length ∧
      ∀ frameData blocks header, (payload body plan.wire).toList = magic ++ frameData →
        parseHeader frameData = some (header, blocks) →
        header.dictionaryId = 0 ∧ header.windowSize ≤ limits.zstdWindow

private theorem loop {limits : BodyCompression.Limits} {body : KBytes} (source : body.wf = true) :
    ∀ {plans : List BufferPlan} {work final : FrameWork},
      PlansCharge limits body plans work final →
      (∀ plan ∈ plans, FrameFacts limits body plan) → work.Fits limits →
      ∀ result, forIn plans work (stepPlan limits body) = .ok result ↔
        final.Fits limits ∧ result = final := by
  intro plans work final charge
  induction charge with
  | nil work =>
    intro _ start result
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro rfl; exact ⟨start, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  | @other plan plans work final other rest ih =>
    intro facts start result
    rw [List.forIn_cons, step_other other]
    simp only [bind, Except.bind]
    exact ih (fun p m => facts p (List.mem_cons_of_mem _ m)) start result
  | @frame plan plans declared frameData blocks header headers work final encoding payloadEq
      parsed chain rest ih =>
    intro facts start result
    obtain ⟨inside, long, frameOk⟩ := facts plan List.mem_cons_self declared encoding
    obtain ⟨noDictionary, windowBound⟩ := frameOk frameData blocks header payloadEq parsed
    obtain ⟨stepped, window⟩ := step_frame source encoding inside long payloadEq parsed
      noDictionary windowBound work
    have scanned := fun next => scan_iff (limits := limits) (declared := declared) source chain
      (retained := 0) (work := work) (result := next) window
    have restFacts : ∀ p ∈ plans, FrameFacts limits body p :=
      fun p m => facts p (List.mem_cons_of_mem _ m)
    rw [List.forIn_cons, stepped]
    cases hs : scanFrameWork limits body header declared
        ((payloadSpan plan.wire).offset + (4 + (frameData.length - blocks.length)))
        blocks.length 0 work with
    | error e =>
      simp only [Except.map, bind, Except.bind]
      constructor
      · intro bad; cases bad
      · rintro ⟨fits, rfl⟩
        have chargeFits := fits_of_le (le_plansCharge rest) fits
        rw [((scanned _).2 ⟨chargeFits, rfl⟩)] at hs
        cases hs
    | ok next =>
      obtain ⟨nextFits, rfl⟩ := (scanned _).1 hs
      simp only [Except.map, bind, Except.bind]
      exact ih restFacts nextFits result

/-- On a buffer's plans of the relation, `measureFrameWork` succeeds exactly
when the declarative charge fits, and then returns it. -/
theorem measureFrameWork_iff {limits : BodyCompression.Limits} {body : KBytes}
    {wires : List Buffer} {buffers : List ExpandedBuffer}
    (wire : BuffersWire limits body wires buffers) {work result : FrameWork}
    (charge : PlansCharge limits body (buffers.map (·.plan)) {} work) :
    measureFrameWork limits body (buffers.map (·.plan)) = .ok result ↔
      work.Fits limits ∧ result = work := by
  obtain ⟨source, layout, descriptors, exact, _⟩ := wire
  have facts : ∀ plan ∈ buffers.map (·.plan), FrameFacts limits body plan := by
    intro plan member declared encoding
    obtain ⟨buffer, bufferMember, rfl⟩ := List.mem_map.mp member
    have inside : buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len :=
      (BuffersFit.mem_fits layout
        (descriptors ▸ List.mem_map_of_mem (f := (·.plan.wire)) bufferMember)).2.2
    obtain ⟨encoded, _, _, content⟩ := exact buffer bufferMember
    rw [encoding] at encoded content
    have long : 8 ≤ buffer.plan.wire.length := encoded.1
    refine ⟨inside, long, ?_⟩
    intro frameData blocks header payloadEq parsed
    obtain ⟨header', frame, window⟩ := content
    obtain ⟨frameData', blocks', _, _, _, input, parsed', noDictionary, _⟩ := frame
    rw [← payload_list source inside long, payloadEq] at input
    have same : frameData = frameData' := List.append_cancel_left input
    subst same
    rw [parsed] at parsed'
    cases parsed'
    exact ⟨noDictionary, window⟩
  have start : ({} : FrameWork).Fits limits := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have run := loop source charge facts start result
  rw [measure_eq]
  cases h : forIn (buffers.map (·.plan)) {} (stepPlan limits body) with
  | error e =>
    simp only [bind, Except.bind]
    constructor
    · intro bad; cases bad
    · intro fits; rw [h] at run; exact absurd (run.2 fits) (by simp)
  | ok r =>
    rw [h, Except.ok.injEq] at run
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    exact run

private theorem charge_exists {limits : BodyCompression.Limits} {body : KBytes}
    (source : body.wf = true) :
    ∀ {buffers : List ExpandedBuffer},
      (∀ buffer ∈ buffers, buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len ∧
        BufferWire limits body buffer) →
      ∀ work, ∃ final, PlansCharge limits body (buffers.map (·.plan)) work final
  | [], _, work => ⟨work, .nil work⟩
  | buffer :: buffers, valid, work => by
    obtain ⟨inside, encoded, _, _, content⟩ := valid buffer List.mem_cons_self
    have restValid := fun b m => valid b (List.mem_cons_of_mem _ m)
    obtain ⟨⟨wire, encoding⟩, bytes⟩ := buffer
    cases encoding with
    | empty =>
      obtain ⟨final, rest⟩ := charge_exists source restValid work
      exact ⟨final, .other (fun _ h => by cases h) rest⟩
    | literal =>
      obtain ⟨final, rest⟩ := charge_exists source restValid work
      exact ⟨final, .other (fun _ h => by cases h) rest⟩
    | zstd declared =>
      obtain ⟨header, frame, _⟩ := content
      obtain ⟨frameData, blocks, headers, input, parsed, chain⟩ := frameWire_headerChain frame
      have long : 8 ≤ wire.length := encoded.1
      rw [← payload_list source inside long] at input
      obtain ⟨final, rest⟩ := charge_exists source restValid
        (chargeChain limits header declared headers 0 work)
      exact ⟨final, .frame rfl input parsed chain rest⟩

/-- Every buffer list of the relation has its declarative frame-work charge. -/
theorem plansCharge_exists {limits : BodyCompression.Limits} {body : KBytes}
    {wires : List Buffer} {buffers : List ExpandedBuffer}
    (wire : BuffersWire limits body wires buffers) :
    ∃ work, PlansCharge limits body (buffers.map (·.plan)) {} work := by
  obtain ⟨source, layout, descriptors, exact, _⟩ := wire
  exact charge_exists source (fun buffer member =>
    ⟨(BuffersFit.mem_fits layout
      (descriptors ▸ List.mem_map_of_mem (f := (·.plan.wire)) member)).2.2,
      exact buffer member⟩) {}

theorem frameWork_iff {limits : BodyCompression.Limits} {body : KBytes} {wires : List Buffer}
    {buffers : List ExpandedBuffer} (wire : BuffersWire limits body wires buffers) :
    (∃ work, measureFrameWork limits body (buffers.map (·.plan)) = .ok work) ↔
      ∀ work, PlansCharge limits body (buffers.map (·.plan)) {} work → work.Fits limits := by
  obtain ⟨charged, charge⟩ := plansCharge_exists wire
  constructor
  · rintro ⟨result, measured⟩ work other
    obtain ⟨fits, rfl⟩ := (measureFrameWork_iff wire charge).1 measured
    exact (measureFrameWork_iff wire other).1 measured |>.2 ▸ fits
  · intro fits
    exact ⟨charged, (measureFrameWork_iff wire charge).2 ⟨fits charged charge, rfl⟩⟩

end Silmaril.Proofs.Formats.Arrow.BodyCompression.MeasureFrameWork

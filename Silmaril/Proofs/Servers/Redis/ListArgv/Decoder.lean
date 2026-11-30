module

public import Silmaril.Servers.Redis.ListArgv.Defs
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ListArgv

open Silmaril.Servers Silmaril.Servers.Redis
open Silmaril.Servers.Redis.ListArgv
open Silmaril.Servers.Redis.ListArgv.Grammar
open Silmaril.Servers.Redis.Data.Lists (Request)

private theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro found
    exact of_decide_eq_true (List.find?_some
      (p := fun candidate => decide (word = Name.token candidate)) found)
  · rintro rfl
    cases name <;> decide

private theorem positive_iff (word : Bytes) (value : Int) :
    positive? word = some value ↔ PositiveDecimal word value := by
  constructor
  · cases word with
    | nil => simp [positive?]
    | cons head tail =>
      simp only [positive?, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      split
      · rename_i valid
        intro h
        cases h
        exact .digits valid.1 valid.2
      · simp
  · intro h
    cases h with
    | digits leading digits =>
      simpa [positive?, leading, List.all_eq_true] using digits

private theorem positive_head {head : UInt8} {tail : Bytes} {value : Int}
    (h : PositiveDecimal (head :: tail) value) : head ≠ 0x2d ∧ head ≠ 0x30 := by
  cases h with
  | digits leading _ =>
    constructor <;> rintro rfl <;> exact (by decide : ¬ LeadingDigit _) leading

private theorem decimal_iff (word : Bytes) (value : Int) :
    decimal? word = some value ↔ Decimal word value := by
  constructor
  · unfold decimal?
    split
    · rename_i zero
      intro h
      cases h
      exact zero ▸ .zero
    · split
      · rename_i head tail _
        split
        · intro h
          obtain ⟨n, positive, rfl⟩ := Option.map_eq_some_iff.mp h
          subst head
          exact .negative ((positive_iff ..).mp positive)
        · exact fun h => .positive ((positive_iff ..).mp h)
      · simp
  · intro h
    cases h with
    | zero => rfl
    | positive h =>
      cases h with
      | @digits head tail leading digits =>
        have spelled := PositiveDecimal.digits leading digits
        obtain ⟨notMinus, notZero⟩ := positive_head spelled
        simp [decimal?, notMinus, notZero, (positive_iff ..).mpr spelled]
    | negative h =>
      simp [decimal?, (positive_iff ..).mpr h]

theorem signed_iff (word : Bytes) (value : Int) :
    signed? word = some value ↔ Signed word value := by
  constructor
  · unfold signed?
    split
    · simp
    · rename_i length
      cases read : decimal? word with
      | none => simp [Option.bind]
      | some n =>
        simp only [bind, Option.bind, Bool.and_eq_true, decide_eq_true_eq]
        split
        · rename_i bounds
          rintro h
          cases h
          exact ⟨Nat.le_of_not_gt length, (decimal_iff ..).mp read, bounds⟩
        · simp
  · rintro ⟨length, spelling, low, high⟩
    simp [signed?, Nat.not_lt.mpr length, (decimal_iff ..).mpr spelling, low, high]

private theorem integer_iff (field : IntegerField) (word : Bytes) (value : Int) :
    readInteger field word = .ok value ↔ Integer field word value := by
  cases read : signed? word with
  | none =>
    simp [readInteger, read, Integer, ← signed_iff]
  | some n =>
    by_cases bounds : field.InRange n <;> by_cases rank : field = .rank ∧ n = 0 <;>
      simp [readInteger, read, Integer, ← signed_iff, bounds, rank, not_and] <;>
      aesop

private theorem otherKeyword {word : Bytes} {first second : String}
    (distinct : ascii first ≠ ascii second) (h : Keyword word second) : ¬ Keyword word first :=
  fun both => distinct (both.symm.trans h)

private theorem direction_iff {word : Bytes} {side} :
    readDirection word = .ok side ↔ Direction word side := by
  constructor
  · unfold readDirection
    split
    · rintro h
      cases h
      exact .left ‹_›
    · split
      · rintro h
        cases h
        exact .right ‹_›
      · simp
  · intro h
    cases h with
    | left h => simp [readDirection, h]
    | right h =>
      simp [readDirection, h, otherKeyword (by decide : ascii "LEFT" ≠ ascii "RIGHT") h]

private theorem placement_iff {word : Bytes} {place} :
    readPlacement word = .ok place ↔ InsertPlacement word place := by
  constructor
  · unfold readPlacement
    split
    · rintro h
      cases h
      exact .before ‹_›
    · split
      · rintro h
        cases h
        exact .after ‹_›
      · simp
  · intro h
    cases h with
    | before h => simp [readPlacement, h]
    | after h =>
      simp [readPlacement, h, otherKeyword (by decide : ascii "BEFORE" ≠ ascii "AFTER") h]

private theorem order_iff {word : Bytes} {order} :
    readOrder word = .ok order ↔ Ordering word order := by
  constructor
  · unfold readOrder
    split
    · rintro h
      cases h
      exact .oneByOne ‹_›
    · split
      · rintro h
        cases h
        exact .bulk ‹_›
      · simp
  · intro h
    cases h with
    | oneByOne h => simp [readOrder, h]
    | bulk h => simp [readOrder, h, otherKeyword (by decide : ascii "OBO" ≠ ascii "BULK") h]

private theorem bind_ok {α β : Type} {first : Except Error α} {next : α → Except Error β}
    {result : β} :
    (first >>= next) = .ok result ↔ ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [bind, Except.bind]

private theorem pure_ok {α : Type} {a b : α} :
    (pure a : Except Error α) = .ok b ↔ a = b :=
  ⟨Except.ok.inj, congrArg Except.ok⟩

private theorem position_sound {args opts} (h : readPositionOptions args = .ok opts) :
    PositionOptions args opts := by
  cases args with
  | nil =>
    cases h
    exact .nil
  | cons tag tail =>
    cases tail with
    | nil => simp [readPositionOptions] at h
    | cons word rest =>
      rw [readPositionOptions] at h
      obtain ⟨opt, option, h⟩ := bind_ok.mp h
      obtain ⟨opts', tail, eq⟩ := bind_ok.mp h
      have done := position_sound tail
      obtain rfl := pure_ok.mp eq
      split at option
      · obtain ⟨n, read, eq⟩ := bind_ok.mp option
        obtain rfl := pure_ok.mp eq
        exact .rank ‹_› ((integer_iff ..).mp read) done
      · split at option
        · obtain ⟨n, read, eq⟩ := bind_ok.mp option
          obtain rfl := pure_ok.mp eq
          exact .count ‹_› ((integer_iff ..).mp read) done
        · split at option
          · obtain ⟨n, read, eq⟩ := bind_ok.mp option
            obtain rfl := pure_ok.mp eq
            exact .maxLen ‹_› ((integer_iff ..).mp read) done
          · cases option
termination_by args.length

private theorem position_iff {args opts} :
    readPositionOptions args = .ok opts ↔ PositionOptions args opts := by
  refine ⟨position_sound, ?_⟩
  intro h
  induction h with
  | nil => rfl
  | rank tag number _ ih =>
    simp [readPositionOptions, tag, (integer_iff ..).mpr number, ih, bind, Except.bind, pure, Except.pure]
  | count tag number _ ih =>
    simp [readPositionOptions, tag, (integer_iff ..).mpr number, ih, bind, Except.bind, pure, Except.pure,
      otherKeyword (by decide : ascii "RANK" ≠ ascii "COUNT") tag]
  | maxLen tag number _ ih =>
    simp [readPositionOptions, tag, (integer_iff ..).mpr number, ih, bind, Except.bind, pure, Except.pure,
      otherKeyword (by decide : ascii "RANK" ≠ ascii "MAXLEN") tag,
      otherKeyword (by decide : ascii "COUNT" ≠ ascii "MAXLEN") tag]

private theorem popTail_iff {args count} :
    readMultiPopTail args = .ok count ↔ MultiPopTail args count := by
  constructor
  · unfold readMultiPopTail
    split
    · rintro h
      cases h
      exact .absent
    · split
      · rename_i validTag
        intro h
        obtain ⟨n, number, finished⟩ := bind_ok.mp h
        split at finished
        · rename_i ends
          rw [ends]
          obtain rfl := Except.ok.inj finished
          exact .count validTag ((integer_iff ..).mp number)
        · cases finished
      · simp
    · simp
  · intro h
    cases h with
    | absent => rfl
    | count tag number =>
      simp [readMultiPopTail, tag, (integer_iff ..).mpr number, bind, Except.bind]

private theorem moveTail_iff {args count} :
    readMultiMoveTail args = .ok count ↔ MultiMoveTail args count := by
  constructor
  · unfold readMultiMoveTail
    split
    · rintro h
      cases h
      exact .absent
    · intro h
      obtain ⟨exactly, tag, h⟩ := bind_ok.mp h
      obtain ⟨n, number, h⟩ := bind_ok.mp h
      obtain ⟨order, ordering, eq⟩ := bind_ok.mp h
      split at tag
      · obtain rfl := (Except.ok.inj tag).symm
        obtain rfl := pure_ok.mp eq
        exact .count ‹_› ((integer_iff ..).mp number) (order_iff.mp ordering)
      · split at tag
        · obtain rfl := (Except.ok.inj tag).symm
          obtain rfl := pure_ok.mp eq
          exact .exactly ‹_› ((integer_iff ..).mp number) (order_iff.mp ordering)
        · cases tag
    · simp
  · intro h
    cases h with
    | absent => rfl
    | count tag number ordering =>
      simp [readMultiMoveTail, tag, (integer_iff ..).mpr number, order_iff.mpr ordering,
        bind, Except.bind, pure, Except.pure]
    | exactly tag number ordering =>
      simp [readMultiMoveTail, tag, (integer_iff ..).mpr number, order_iff.mpr ordering,
        otherKeyword (by decide : ascii "COUNT" ≠ ascii "EXACTLY") tag, bind, Except.bind,
        pure, Except.pure]

private theorem multiPop_sound {number : Bytes} {args request}
    (h : readMultiPop number args = .ok request) : MultiPopArgs (number :: args) request := by
  unfold readMultiPop at h
  obtain ⟨n, parsed, h⟩ := bind_ok.mp h
  have intGrammar := (integer_iff ..).mp parsed
  have nonneg : 0 ≤ n := by have pos : 1 ≤ n := intGrammar.2.1; omega
  split at h
  · rename_i key keys dir opts taken dropped
    obtain ⟨side, hSide, h⟩ := bind_ok.mp h
    obtain ⟨count, hCount, eq⟩ := bind_ok.mp h
    obtain rfl := pure_ok.mp eq
    have splitAt : (key :: keys) ++ dir :: opts = args := by
      rw [← taken, ← dropped, List.take_append_drop]
    have enough : n.toNat < args.length := by
      by_contra! short
      rw [(List.drop_eq_nil_iff.mpr short)] at dropped
      cases dropped
    have countEq : Int.ofNat (key :: keys).length = n := by
      rw [← taken, List.length_take_of_le (Nat.le_of_lt enough)]
      exact Int.toNat_of_nonneg nonneg
    rw [← splitAt]
    exact .keys (countEq.symm ▸ intGrammar) (direction_iff.mp hSide) (popTail_iff.mp hCount)
  · cases h

private theorem multiPop_complete {number key : Bytes} {keys : List Bytes} {dir opts side count}
    (num : Integer .numKeys number (Int.ofNat (key :: keys).length))
    (direction : Direction dir side) (tail : MultiPopTail opts count) :
    readMultiPop number ((key :: keys) ++ dir :: opts) = .ok (.inr (.lmpop key keys side count)) := by
  simp [readMultiPop, (integer_iff ..).mpr num, direction_iff.mpr direction, popTail_iff.mpr tail,
    bind, Except.bind, pure, Except.pure]

private theorem args_sound {name : Name} {args request}
    (h : decodeArgs name args = .ok request) : Arguments name args request := by
  unfold decodeArgs at h
  split at h
  all_goals
    first
    | exact .lmpop (multiPop_sound h)
    | obtain rfl := Except.ok.inj h
      constructor
    | simp only [bind_ok, pure_ok] at h
      obtain ⟨_, hRead, rfl⟩ := h
      first
      | exact .lpopCount ((integer_iff ..).mp hRead)
      | exact .lindex ((integer_iff ..).mp hRead)
      | exact .lset ((integer_iff ..).mp hRead)
      | exact .linsert (placement_iff.mp hRead)
      | exact .lpos (position_iff.mp hRead)
      | exact .lrem ((integer_iff ..).mp hRead)
      | exact .rpopCount ((integer_iff ..).mp hRead)
    | simp only [bind_ok, pure_ok] at h
      obtain ⟨_, hFirst, _, hSecond, rfl⟩ := h
      first
      | exact .lrange ((integer_iff ..).mp hFirst) ((integer_iff ..).mp hSecond)
      | exact .ltrim ((integer_iff ..).mp hFirst) ((integer_iff ..).mp hSecond)
      | exact .lmove (direction_iff.mp hFirst) (direction_iff.mp hSecond)
    | simp only [bind_ok, pure_ok] at h
      obtain ⟨_, hFirst, _, hSecond, _, hTail, rfl⟩ := h
      exact .lmovem (direction_iff.mp hFirst) (direction_iff.mp hSecond) (moveTail_iff.mp hTail)
    | cases h

private theorem args_complete {name : Name} {args request}
    (h : Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | lmpop h =>
    cases h with
    | @keys number key keys dir side opts count num direction tail =>
      cases keys <;> exact multiPop_complete num direction tail
  | _ =>
    simp_all [decodeArgs, ← integer_iff, ← placement_iff, ← position_iff,
      ← direction_iff, ← moveTail_iff, bind, Except.bind, pure, Except.pure]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => simp [decode]
    | cons word args =>
      rw [decode]
      split
      · simp
      · rename_i found
        exact fun h => .command ((name_iff ..).mp found) (args_sound h)
  · intro h
    cases h with
    | command name args => simp [decode, (name_iff ..).mpr name, args_complete args]

theorem driveFrame_executed_iff (limits : Data.Limits) (store : Data.Store) (id : Nat)
    (bytes rest : Bytes) (request : Request) (reply : Data.Response) (next : Data.Store) :
    driveFrame limits store id bytes = (.ok (.executed ⟨id, request, reply⟩, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ Parses argv request ∧ bytes = wire ++ rest ∧
        Data.Lists.atomic limits store request reply next := by
  constructor
  · unfold driveFrame
    split
    · simp
    · rename_i argv suffix read
      split
      · simp
      · rename_i command decoded
        intro driven
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := by
          simpa [Prod.mk.injEq, State.Op.mk.injEq] using driven
        obtain ⟨wire, frame, splitAt⟩ := (Wire.readFrame_iff ..).mp read
        exact ⟨wire, argv, frame, (decode_iff ..).mp decoded, splitAt, rfl⟩
  · rintro ⟨wire, argv, frame, parsed, splitAt, handled⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨wire, frame, splitAt⟩
    change Data.Lists.step limits store request = (reply, next) at handled
    simp [driveFrame, read, (decode_iff ..).mpr parsed, handled]

theorem driveFrame_rejected_iff (limits : Data.Limits) (store : Data.Store) (id : Nat)
    (bytes rest : Bytes) (reason : Error) (next : Data.Store) :
    driveFrame limits store id bytes = (.ok (.rejected reason, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ decode argv = .error reason ∧ bytes = wire ++ rest ∧
        next = store := by
  constructor
  · unfold driveFrame
    split
    · simp
    · rename_i argv suffix read
      split
      · rename_i error rejected
        intro h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa [Prod.mk.injEq] using h
        obtain ⟨wire, frame, splitAt⟩ := (Wire.readFrame_iff ..).mp read
        exact ⟨wire, argv, frame, rejected, splitAt, rfl⟩
      · simp
  · rintro ⟨wire, argv, frame, rejected, splitAt, rfl⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨wire, frame, splitAt⟩
    simp [driveFrame, read, rejected]

end Silmaril.Proofs.Servers.Redis.ListArgv

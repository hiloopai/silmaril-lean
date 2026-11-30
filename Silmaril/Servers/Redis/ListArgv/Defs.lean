module

public import Silmaril.Servers.Redis.Data.Lists.Defs
public import Silmaril.Servers.Redis.Wire.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.ListArgv

open Data.Lists (Side Placement PositionOption MoveOrder MoveCount Request)

inductive Name where
  | lpush | lpop | llen | lindex | lrange | lset | linsert | lpos | lrem | ltrim
  | lpushx | rpush | rpushx | rpop | lmove | rpoplpush | lmpop | lmovem
  deriving DecidableEq, Repr

def ascii (text : String) : Bytes := text.toUTF8.data.toList

def Name.token : Name → Bytes
  | .lpush => ascii "LPUSH"
  | .lpop => ascii "LPOP"
  | .llen => ascii "LLEN"
  | .lindex => ascii "LINDEX"
  | .lrange => ascii "LRANGE"
  | .lset => ascii "LSET"
  | .linsert => ascii "LINSERT"
  | .lpos => ascii "LPOS"
  | .lrem => ascii "LREM"
  | .ltrim => ascii "LTRIM"
  | .lpushx => ascii "LPUSHX"
  | .rpush => ascii "RPUSH"
  | .rpushx => ascii "RPUSHX"
  | .rpop => ascii "RPOP"
  | .lmove => ascii "LMOVE"
  | .rpoplpush => ascii "RPOPLPUSH"
  | .lmpop => ascii "LMPOP"
  | .lmovem => ascii "LMOVEM"

/-- ASCII case-insensitive equality of a whole token with an uppercase keyword. -/
def Keyword (word : Bytes) (upper : String) : Prop := foldName word = ascii upper

instance (word : Bytes) (upper : String) : Decidable (Keyword word upper) :=
  inferInstanceAs (Decidable (foldName word = ascii upper))

inductive IntegerField where
  | index | removalCount | rank | positionCount | maxLen | popCount | numKeys | multiCount
  deriving DecidableEq, Repr

def longMin : Int := -9223372036854775808
def longMax : Int := 9223372036854775807

/-- Value restrictions applied after a successful signed LP64 lexical conversion. -/
def IntegerField.InRange (field : IntegerField) (value : Int) : Prop :=
  match field with
  | .index => True
  | .removalCount | .rank => -longMax ≤ value
  | .positionCount | .maxLen | .popCount => 0 ≤ value
  | .numKeys | .multiCount => 1 ≤ value

instance (field : IntegerField) (value : Int) : Decidable (field.InRange value) := by
  cases field <;> unfold IntegerField.InRange <;> infer_instance

inductive Error where
  | missingCommand
  | unsupportedCommand
  | wrongArity (name : Name)
  | syntax
  | invalidInteger (field : IntegerField)
  | outOfRange (field : IntegerField)
  | zeroRank
  deriving DecidableEq, Repr

namespace Grammar

def Digit (byte : UInt8) : Prop := Resp.Grammar.isDigit byte = true

instance (byte : UInt8) : Decidable (Digit byte) :=
  inferInstanceAs (Decidable (Resp.Grammar.isDigit byte = true))

def LeadingDigit (byte : UInt8) : Prop := 0x31 ≤ byte ∧ byte ≤ 0x39

instance (byte : UInt8) : Decidable (LeadingDigit byte) :=
  inferInstanceAs (Decidable (0x31 ≤ byte ∧ byte ≤ 0x39))

/-- Numeric value of a digit sequence, used after checking the digit bytes. -/
def magnitude (digits : Bytes) : Int :=
  Int.ofNat (Resp.Grammar.decimalValue digits)

inductive PositiveDecimal : Bytes → Int → Prop where
  | digits {head tail} : LeadingDigit head → (∀ byte ∈ tail, Digit byte) →
      PositiveDecimal (head :: tail) (magnitude (head :: tail))

/-- Canonical decimal spelling, with a separate production for the sole zero spelling. -/
inductive Decimal : Bytes → Int → Prop where
  | zero : Decimal [0x30] 0
  | positive {word value} : PositiveDecimal word value → Decimal word value
  | negative {word value} : PositiveDecimal word value → Decimal (0x2d :: word) (-value)

/-- Every signed 64-bit canonical spelling fits in at most 20 bytes. -/
def Signed (word : Bytes) (value : Int) : Prop :=
  word.length ≤ 20 ∧ Decimal word value ∧ longMin ≤ value ∧ value ≤ longMax

def Integer (field : IntegerField) (word : Bytes) (value : Int) : Prop :=
  Signed word value ∧ field.InRange value ∧ (field = .rank → value ≠ 0)

inductive Direction : Bytes → Side → Prop where
  | left {word} : Keyword word "LEFT" → Direction word .left
  | right {word} : Keyword word "RIGHT" → Direction word .right

inductive InsertPlacement : Bytes → Placement → Prop where
  | before {word} : Keyword word "BEFORE" → InsertPlacement word .before
  | after {word} : Keyword word "AFTER" → InsertPlacement word .after

inductive Ordering : Bytes → MoveOrder → Prop where
  | oneByOne {word} : Keyword word "OBO" → Ordering word .oneByOne
  | bulk {word} : Keyword word "BULK" → Ordering word .bulk

/-- Options are validated in argv order, including repeated keywords. -/
inductive PositionOptions : List Bytes → List PositionOption → Prop where
  | nil : PositionOptions [] []
  | rank {tag word n tail opts} : Keyword tag "RANK" → Integer .rank word n → PositionOptions tail opts →
      PositionOptions (tag :: word :: tail) (.rank n :: opts)
  | count {tag word n tail opts} : Keyword tag "COUNT" → Integer .positionCount word n → PositionOptions tail opts →
      PositionOptions (tag :: word :: tail) (.count n :: opts)
  | maxLen {tag word n tail opts} : Keyword tag "MAXLEN" → Integer .maxLen word n → PositionOptions tail opts →
      PositionOptions (tag :: word :: tail) (.maxLen n :: opts)

inductive MultiPopTail : List Bytes → Option Int → Prop where
  | absent : MultiPopTail [] none
  | count {tag count n} : Keyword tag "COUNT" → Integer .multiCount count n →
      MultiPopTail [tag, count] (some n)

inductive MultiMoveTail : List Bytes → Option MoveCount → Prop where
  | absent : MultiMoveTail [] none
  | count {tag count n word order} : Keyword tag "COUNT" → Integer .multiCount count n → Ordering word order →
      MultiMoveTail [tag, count, word] (some (.upTo n order))
  | exactly {tag count n word order} : Keyword tag "EXACTLY" → Integer .multiCount count n → Ordering word order →
      MultiMoveTail [tag, count, word] (some (.exactly n order))

/-- The key declaration counts exactly the nonempty prefix before the direction slot.
Keys can have any spelling, including the spelling of a direction or option. -/
inductive MultiPopArgs : List Bytes → Request → Prop where
  | keys {number key keys dir side opts count} : Integer .numKeys number (Int.ofNat (key :: keys).length) →
      Direction dir side → MultiPopTail opts count →
      MultiPopArgs (number :: ((key :: keys) ++ dir :: opts))
        (.inr (.lmpop key keys side count))

inductive Arguments : Name → List Bytes → Request → Prop where
  | lpush {key value more} : Arguments .lpush (key :: value :: more) (.inl (.lpush key value more))
  | lpop {key} : Arguments .lpop [key] (.inl (.lpop key))
  | lpopCount {key word count} : Integer .popCount word count → Arguments .lpop [key, word] (.inr (.lpop key count))
  | llen {key} : Arguments .llen [key] (.inr (.llen key))
  | lindex {key word index} : Integer .index word index → Arguments .lindex [key, word] (.inr (.lindex key index))
  | lrange {key start stop first last} : Integer .index start first → Integer .index stop last →
      Arguments .lrange [key, start, stop] (.inr (.lrange key first last))
  | lset {key word index value} : Integer .index word index →
      Arguments .lset [key, word, value] (.inr (.lset key index value))
  | linsert {key word place pivot value} : InsertPlacement word place →
      Arguments .linsert [key, word, pivot, value] (.inr (.linsert key place pivot value))
  | lpos {key value args opts} : PositionOptions args opts →
      Arguments .lpos (key :: value :: args) (.inr (.lpos key value opts))
  | lrem {key word count value} : Integer .removalCount word count →
      Arguments .lrem [key, word, value] (.inr (.lrem key count value))
  | ltrim {key start stop first last} : Integer .index start first → Integer .index stop last →
      Arguments .ltrim [key, start, stop] (.inr (.ltrim key first last))
  | lpushx {key value more} : Arguments .lpushx (key :: value :: more) (.inr (.lpushx key value more))
  | rpush {key value more} : Arguments .rpush (key :: value :: more) (.inr (.rpush key value more))
  | rpushx {key value more} : Arguments .rpushx (key :: value :: more) (.inr (.rpushx key value more))
  | rpop {key} : Arguments .rpop [key] (.inr (.rpop key none))
  | rpopCount {key word count} : Integer .popCount word count →
      Arguments .rpop [key, word] (.inr (.rpop key (some count)))
  | lmove {source dest fromWord toWord fromSide toSide} : Direction fromWord fromSide → Direction toWord toSide →
      Arguments .lmove [source, dest, fromWord, toWord] (.inr (.lmove source dest fromSide toSide))
  | rpoplpush {source dest} : Arguments .rpoplpush [source, dest] (.inr (.rpoplpush source dest))
  | lmpop {args request} : MultiPopArgs args request → Arguments .lmpop args request
  | lmovem {source dest fromWord toWord fromSide toSide args count} : Direction fromWord fromSide → Direction toWord toSide → MultiMoveTail args count →
      Arguments .lmovem (source :: dest :: fromWord :: toWord :: args)
        (.inr (.lmovem source dest fromSide toSide count))

end Grammar

/-- The accepted argv profile for the existing typed list family. -/
inductive Parses : List Bytes → Request → Prop where
  | command {word name args request} : foldName word = name.token → Grammar.Arguments name args request →
      Parses (word :: args) request

-- The proof module verifies the executable intermediate readers against the grammar above.
def name? (word : Bytes) : Option Name :=
  ([.lpush, .lpop, .llen, .lindex, .lrange, .lset, .linsert, .lpos, .lrem, .ltrim,
    .lpushx, .rpush, .rpushx, .rpop, .lmove, .rpoplpush, .lmpop, .lmovem] : List Name).find?
    (fun name => decide (word = name.token))

def positive? : Bytes → Option Int
  | [] => none
  | head :: tail =>
    if Grammar.LeadingDigit head && tail.all (fun byte => decide (Grammar.Digit byte)) then
      some (Grammar.magnitude (head :: tail))
    else none

def decimal? (word : Bytes) : Option Int :=
  if word = [0x30] then some 0 else
  match word with
  | head :: tail =>
    if head = 0x2d then (positive? tail).map Neg.neg else positive? word
  | [] => none

def signed? (word : Bytes) : Option Int := do
  if word.length > 20 then none else
    let value ← decimal? word
    if longMin ≤ value && value ≤ longMax then some value else none

def readInteger (field : IntegerField) (word : Bytes) : Except Error Int :=
  match signed? word with
  | none => .error (.invalidInteger field)
  | some value =>
    if ¬ field.InRange value then .error (.outOfRange field) else
    if field = .rank ∧ value = 0 then .error .zeroRank else .ok value

def readDirection (word : Bytes) : Except Error Side :=
  if Keyword word "LEFT" then .ok .left else
  if Keyword word "RIGHT" then .ok .right else .error .syntax

def readPlacement (word : Bytes) : Except Error Placement :=
  if Keyword word "BEFORE" then .ok .before else
  if Keyword word "AFTER" then .ok .after else .error .syntax

def readOrder (word : Bytes) : Except Error MoveOrder :=
  if Keyword word "OBO" then .ok .oneByOne else
  if Keyword word "BULK" then .ok .bulk else .error .syntax

def readPositionOptions : List Bytes → Except Error (List PositionOption)
  | [] => .ok []
  | tag :: word :: rest => do
    let parse : Except Error PositionOption :=
      if Keyword tag "RANK" then (do return .rank (← readInteger .rank word))
      else if Keyword tag "COUNT" then (do return .count (← readInteger .positionCount word))
      else if Keyword tag "MAXLEN" then (do return .maxLen (← readInteger .maxLen word))
      else throw .syntax
    let option ← parse
    return option :: (← readPositionOptions rest)
  | [_] => .error .syntax

def readMultiPopTail : List Bytes → Except Error (Option Int)
  | [] => .ok none
  | tag :: word :: rest =>
    if Keyword tag "COUNT" then do
      let count ← readInteger .multiCount word
      if rest = [] then .ok (some count) else .error .syntax
    else .error .syntax
  | [_] => .error .syntax

def readMultiMoveTail : List Bytes → Except Error (Option MoveCount)
  | [] => .ok none
  | [tag, word, order] => do
    let mode : Except Error Bool :=
      if Keyword tag "COUNT" then .ok false else
      if Keyword tag "EXACTLY" then .ok true else .error .syntax
    let exact ← mode
    let count ← readInteger .multiCount word
    let ordering ← readOrder order
    return some (if exact then .exactly count ordering else .upTo count ordering)
  | _ => .error .syntax

def readMultiPop (number : Bytes) (args : List Bytes) : Except Error Request := do
  let n ← readInteger .numKeys number
  match args.take n.toNat, args.drop n.toNat with
  | key :: keys, dir :: opts =>
    let side ← readDirection dir
    let count ← readMultiPopTail opts
    return .inr (.lmpop key keys side count)
  | _, _ => throw .syntax

def decodeArgs : Name → List Bytes → Except Error Request
  | .lpush, key :: value :: more => .ok (.inl (.lpush key value more))
  | .lpop, [key] => .ok (.inl (.lpop key))
  | .lpop, [key, word] => do return .inr (.lpop key (← readInteger .popCount word))
  | .llen, [key] => .ok (.inr (.llen key))
  | .lindex, [key, word] => do return .inr (.lindex key (← readInteger .index word))
  | .lrange, [key, start, stop] => do
    return .inr (.lrange key (← readInteger .index start) (← readInteger .index stop))
  | .lset, [key, word, value] => do return .inr (.lset key (← readInteger .index word) value)
  | .linsert, [key, word, pivot, value] => do
    return .inr (.linsert key (← readPlacement word) pivot value)
  | .lpos, key :: value :: args => do
    return .inr (.lpos key value (← readPositionOptions args))
  | .lrem, [key, word, value] => do return .inr (.lrem key (← readInteger .removalCount word) value)
  | .ltrim, [key, start, stop] => do
    return .inr (.ltrim key (← readInteger .index start) (← readInteger .index stop))
  | .lpushx, key :: value :: more => .ok (.inr (.lpushx key value more))
  | .rpush, key :: value :: more => .ok (.inr (.rpush key value more))
  | .rpushx, key :: value :: more => .ok (.inr (.rpushx key value more))
  | .rpop, [key] => .ok (.inr (.rpop key none))
  | .rpop, [key, word] => do return .inr (.rpop key (some (← readInteger .popCount word)))
  | .lmove, [source, dest, fromWord, toWord] => do
    return .inr (.lmove source dest (← readDirection fromWord) (← readDirection toWord))
  | .rpoplpush, [source, dest] => .ok (.inr (.rpoplpush source dest))
  | .lmpop, number :: key :: dir :: rest => readMultiPop number (key :: dir :: rest)
  | .lmovem, source :: dest :: fromWord :: toWord :: args => do
    return .inr (.lmovem source dest (← readDirection fromWord) (← readDirection toWord)
      (← readMultiMoveTail args))
  | name, _ => .error (.wrongArity name)

/-- Decode a single list request from already framed argv. -/
def decode : List Bytes → Except Error Request
  | [] => .error .missingCommand
  | word :: args =>
    match name? (foldName word) with
    | none => .error .unsupportedCommand
    | some name => decodeArgs name args

inductive Event where
  | executed (operation : State.Op Request Data.Response)
  | rejected (reason : Error)
  deriving Repr

abbrev FrameResult := Except (Resp.FramingError × Bytes) (Event × Bytes)

/-- Read one frame with Wire and dispatch only accepted argv to the existing list handler. -/
def driveFrame (limits : Data.Limits) (store : Data.Store) (id : Nat) (bytes : Bytes) :
    FrameResult × Data.Store :=
  match Wire.readFrame bytes with
  | .error reason => (.error (reason, bytes), store)
  | .ok (argv, rest) =>
    match decode argv with
    | .error reason => (.ok (.rejected reason, rest), store)
    | .ok request =>
      let (reply, next) := Data.Lists.step limits store request
      (.ok (.executed ⟨id, request, reply⟩, rest), next)

end Silmaril.Servers.Redis.ListArgv

end

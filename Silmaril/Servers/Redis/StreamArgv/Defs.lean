module

public import Silmaril.Servers.Redis.Data.Stream.AddNoMkstream.Defs
public import Silmaril.Servers.Redis.Data.Stream.Generated.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs
public import Silmaril.Servers.Redis.StringArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.StreamArgv

open Data.Stream (ID Bound Entry)
open Data.Stream.AddNoMkstream (Trim)
open ListArgv (Keyword ascii signed?)

inductive Name where
  | xadd | xlen | xdel | xrange | xrevrange | xtrim
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .xadd => ascii "XADD"
  | .xlen => ascii "XLEN"
  | .xdel => ascii "XDEL"
  | .xrange => ascii "XRANGE"
  | .xrevrange => ascii "XREVRANGE"
  | .xtrim => ascii "XTRIM"

def baseName? (word : Bytes) : Option Name :=
  ([.xadd, .xlen, .xdel, .xrange, .xrevrange] : List Name).find? (fun name => word == name.token)

def name? (word : Bytes) : Option Name :=
  if word = Name.xtrim.token then some .xtrim else baseName? word

/-- The stream requests in the unclocked byte profile. -/
inductive Request where
  | base (command : Data.Stream.Command)
  | generated (key : Key) (ms : UInt64) (fieldValue : Bytes × Bytes)
      (more : List (Bytes × Bytes) := []) (noMkstream : Bool := false)
  | xtrimMaxLen (key : Key) (maxlen : Nat)
  | xtrimMinID (key : Key) (cutoff : ID)
  | xaddMaxLen (key : Key) (maxlen : Nat) (entry : Entry)
  | xaddMinID (key : Key) (cutoff : ID) (entry : Entry)
  | xaddNoMkstream (key : Key) (trim : Trim) (entry : Entry)
  deriving DecidableEq, Repr

/-- The selected explicit-ID and trim handlers do not read time. -/
def Request.step (store : Data.Store) : Request → Data.Response × Data.Store
  | .base command => Data.Stream.step store command
  | .generated key ms fieldValue more noMkstream =>
    Data.Stream.Generated.millisecondsStep store key ms fieldValue more noMkstream
  | .xtrimMaxLen key maxlen => Data.Stream.Trim.step 0 store (.xtrimMaxLen key maxlen)
  | .xtrimMinID key cutoff => Data.Stream.TrimMinID.step 0 store (.xtrimMinID key cutoff)
  | .xaddMaxLen key maxlen entry => Data.Stream.AddMaxLen.step 0 store (.xaddMaxLen key maxlen entry)
  | .xaddMinID key cutoff entry => Data.Stream.AddMinID.step 0 store (.xaddMinID key cutoff entry)
  | .xaddNoMkstream key trim entry =>
    Data.Stream.AddNoMkstream.step 0 store (.xaddNoMkstream key trim entry)

inductive Error where
  | wrongArity (name : Name)
  | invalidID
  | entryTooLarge
  | rangeOptions
  | rangeInteger
  | trimOptions
  | trimInteger
  | trimNegative
  deriving DecidableEq, Repr

/-- Read one canonical unsigned 64-bit decimal component before converting to UInt64. -/
def component? (word : Bytes) : Option UInt64 :=
  if word.length ≤ 20 ∧ word ≠ [] ∧
      (word.head? = some 0x30 → word.length = 1) ∧ word.all Resp.Grammar.isDigit then
    let value := Resp.Grammar.decimalValue word
    if value < UInt64.size then some (UInt64.ofNat value) else none
  else none

/-- The longest full spelling uses two 20-digit components and one separator. -/
def id? (word : Bytes) : Option ID :=
  if (word.drop 41).isEmpty then do
    let [ms, seq] := word.splitOn 0x2d | none
    return ⟨← component? ms, ← component? seq⟩
  else none

/-- The sentinels only occur in ranges. A numeric endpoint is inclusive and complete. -/
def bound? (word : Bytes) : Option Bound :=
  if word = ascii "-" then some .minimum
  else if word = ascii "+" then some .maximum
  else (id? word).map fun id => .id id false

def payloadSize (args : List Bytes) : Nat :=
  args.foldl (fun size arg => size + arg.length) 0

def maxEntryBytes : Nat := 1024 * 1024 * 1024

def require {α : Type} (reason : Error) (result : Option α) : Except Error α :=
  result.elim (.error reason) .ok

def readCount : List Bytes → Except Error (Option Int)
  | [] => .ok none
  | [tag, count] =>
    if Keyword tag "COUNT" then require .rangeInteger ((signed? count).map some)
    else .error .rangeOptions
  | _ => .error .rangeOptions

def readRange (key lo hi : Bytes) (options : List Bytes) (reverse : Bool) : Except Error Data.Stream.Command := do
  let start ← require .invalidID (bound? lo)
  let stop ← require .invalidID (bound? hi)
  let count ← readCount options
  return if reverse then .xrevrange key stop start count else .xrange key start stop count

def readEntry (word : Bytes) (payload : List Bytes) : Except Error Entry := do
  let id ← require .invalidID (id? word)
  let field :: value :: rest := payload | .error (.wrongArity .xadd)
  let fields ← require (.wrongArity .xadd) (StringArgv.Internal.readPairs rest [])
  if payloadSize payload > maxEntryBytes then .error .entryTooLarge
  else .ok ⟨id, (field, value), fields⟩

namespace Generated

def milliseconds? (word : Bytes) : Option UInt64 :=
  match word.splitOn 0x2d with
  | [ms, star] => if star = [0x2a] then component? ms else none
  | _ => none

def readEntry (payload : List Bytes) : Except Error (Bytes × Bytes × List (Bytes × Bytes)) := do
  let field :: value :: rest := payload | .error (.wrongArity .xadd)
  let fields ← require (.wrongArity .xadd) (StringArgv.Internal.readPairs rest [])
  if payloadSize payload > maxEntryBytes then .error .entryTooLarge
  else .ok (field, value, fields)

def read (key token : Bytes) (payload : List Bytes) (noMkstream : Bool) : Except Error Request := do
  let ms ← require .invalidID (milliseconds? token)
  let (field, value, more) ← readEntry payload
  return .generated key ms (field, value) more noMkstream

def decodeArgs : List Bytes → Option (Except Error Request)
  | key :: token :: payload =>
    if Keyword token "NOMKSTREAM" then
      match payload with
      | token :: payload =>
        if (milliseconds? token).isSome then some (read key token payload true) else none
      | _ => none
    else if (id? token).isSome then none
    else if (milliseconds? token).isSome then some (read key token payload false)
    else none
  | _ => none

inductive Spec : List Bytes → Request → Prop where
  | bare {key token field value rest ms fields} :
      ¬Keyword token "NOMKSTREAM" → id? token = none → milliseconds? token = some ms →
      StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      Spec (key :: token :: field :: value :: rest)
        (.generated key ms (field, value) fields false)
  | nomkstream {key modifier token field value rest ms fields} :
      Keyword modifier "NOMKSTREAM" → milliseconds? modifier = none →
      milliseconds? token = some ms →
      StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      Spec (key :: modifier :: token :: field :: value :: rest)
        (.generated key ms (field, value) fields true)

def decode (argv : List Bytes) : Option (Except Error Request) := decodeArgs argv

end Generated

def decodeBaseArgs : Name → List Bytes → Except Error Data.Stream.Command
  | .xadd, key :: word :: field :: value :: rest =>
    (readEntry word (field :: value :: rest)).map fun entry => .xadd key entry false
  | .xlen, [key] => .ok (.xlen key)
  | .xdel, key :: word :: rest => do
    let id ← require .invalidID (id? word)
    let ids ← require .invalidID (rest.mapM id?)
    return .xdel key id ids
  | .xrange, key :: lo :: hi :: opts => readRange key lo hi opts false
  | .xrevrange, key :: hi :: lo :: opts => readRange key lo hi opts true
  | name, _ => .error (.wrongArity name)

def readTrimThreshold : List Bytes → Except Error Bytes
  | [word] => .ok word
  | [marker, word] => if marker = ascii "=" then .ok word else .error .trimOptions
  | _ => .error .trimOptions

def readMaxLen (word : Bytes) : Except Error Nat := do
  let count ← require .trimInteger (signed? word)
  if 0 ≤ count then return count.toNat else .error .trimNegative

def readTrim (key tag : Bytes) (threshold : List Bytes) : Except Error Request := do
  let word ← readTrimThreshold threshold
  if Keyword tag "MAXLEN" then
    return .xtrimMaxLen key (← readMaxLen word)
  else if Keyword tag "MINID" then
    return .xtrimMinID key (← require .invalidID (id? word))
  else .error .trimOptions

/-- An exact marker consumes a token only when a threshold follows it. -/
def splitAddThreshold (first : Bytes) : List Bytes → Bytes × List Bytes
  | [] => (first, [])
  | second :: rest => if first = ascii "=" then (second, rest) else (first, second :: rest)

def readAddEntry : List Bytes → Except Error Entry
  | word :: payload => readEntry word payload
  | [] => .error (.wrongArity .xadd)

/-- Select an exact strategy and read its threshold before the entry and payload. -/
def readAddTrim? (tag first : Bytes) (tail : List Bytes) : Option (Except Error (Trim × Entry)) :=
  let (word, entryArgs) := splitAddThreshold first tail
  if Keyword tag "MAXLEN" then some do
    let count ← readMaxLen word
    return (.maxLen count, ← readAddEntry entryArgs)
  else if Keyword tag "MINID" then some do
    let cutoff ← require .invalidID (id? word)
    return (.minID cutoff, ← readAddEntry entryArgs)
  else none

def Request.addTrim (key : Key) (trim : Trim) (entry : Entry) : Request :=
  match trim with
  | .maxLen count => .xaddMaxLen key count entry
  | .minID cutoff => .xaddMinID key cutoff entry

/-- The pattern enforces the XADD registry minimum before reading trim options. -/
def decodeAddTrim : List Bytes → Option (Except Error Request)
  | key :: tag :: first :: second :: rest =>
    (readAddTrim? tag first (second :: rest)).map (·.map fun (trim, entry) =>
      Request.addTrim key trim entry)
  | _ => none

def readAddNoMkstreamTrim (key tag first : Bytes) (tail : List Bytes) :
    Option (Except Error Request) :=
  (readAddTrim? tag first tail).map (·.map fun (trim, entry) => .xaddNoMkstream key trim entry)

/-- Look for NOMKSTREAM exactly after the threshold, consuming an exact marker
only when a threshold follows. Reuse the prefix order's threshold and entry parser. -/
def decodeAddPostNoMkstream (key tag first second : Bytes) (rest : List Bytes) :
    Option (Except Error Request) :=
  if first = ascii "=" then
    match rest with
    | modifier :: tail =>
      if Keyword modifier "NOMKSTREAM" then readAddNoMkstreamTrim key tag first (second :: tail)
      else none
    | [] => none
  else if Keyword second "NOMKSTREAM" then readAddNoMkstreamTrim key tag first rest
  else none

/-- One NOMKSTREAM before the ID, optionally on either side of one exact trim.
The outer pattern enforces the registry minimum before reading options. -/
def decodeAddNoMkstream : List Bytes → Option (Except Error Request)
  | key :: token :: first :: second :: rest =>
    if Keyword token "NOMKSTREAM" then
      readAddNoMkstreamTrim key first second rest <|>
        some ((readEntry first (second :: rest)).map fun entry => .base (.xadd key entry true))
    else decodeAddPostNoMkstream key token first second rest
  | _ => none

def decodeArgs : Name → List Bytes → Except Error Request
  | .xtrim, key :: tag :: word :: rest => readTrim key tag (word :: rest)
  | .xtrim, _ => .error (.wrongArity .xtrim)
  | .xadd, args =>
    match decodeAddNoMkstream args with
    | some result => result
    | none => (decodeAddTrim args).getD ((decodeBaseArgs .xadd args).map Request.base)
  | name, args => (decodeBaseArgs name args).map Request.base

def decodeXaddWithGenerated (args : List Bytes) : Except Error Request :=
  (Generated.decode args).getD (decodeArgs .xadd args)

def decodeWithGenerated : List Bytes → Option (Except Error Request)
  | [] => none
  | word :: args =>
    (name? (foldName word)).map fun name =>
      if name = .xadd then decodeXaddWithGenerated args else decodeArgs name args

def decodeBase : List Bytes → Option (Except Error Data.Stream.Command)
  | [] => none
  | word :: args => (baseName? (foldName word)).map fun name => decodeBaseArgs name args

/-- A selected name owns even its rejected arguments. None means an absent route. -/
def decode : List Bytes → Option (Except Error Request)
  | [] => none
  | word :: args => (name? (foldName word)).map fun name => decodeArgs name args

namespace Grammar

/-- Canonical unsigned components use the same digit grammar as RESP lengths. -/
def Component (word : Bytes) (component : UInt64) : Prop :=
  ∃ n, Resp.Grammar.Decimal word n ∧ word.length ≤ 20 ∧ n < UInt64.size ∧
    component = UInt64.ofNat n

inductive BaseArguments : Name → List Bytes → Data.Stream.Command → Prop where
  | xadd {key word field value rest id fields} :
      id? word = some id → StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      BaseArguments .xadd (key :: word :: field :: value :: rest)
        (.xadd key ⟨id, (field, value), fields⟩ false)
  | xlen {key} : BaseArguments .xlen [key] (.xlen key)
  | xdel {key word rest id ids} : id? word = some id → rest.mapM id? = some ids →
      BaseArguments .xdel (key :: word :: rest) (.xdel key id ids)
  | xrange {key lo hi opts start stop count} :
      bound? lo = some start → bound? hi = some stop → readCount opts = .ok count →
      BaseArguments .xrange (key :: lo :: hi :: opts) (.xrange key start stop count)
  | xrevrange {key hi lo opts start stop count} :
      bound? lo = some start → bound? hi = some stop → readCount opts = .ok count →
      BaseArguments .xrevrange (key :: hi :: lo :: opts) (.xrevrange key stop start count)

def ExactThreshold (args : List Bytes) (word : Bytes) : Prop :=
  args = [word] ∨ args = [ascii "=", word]

inductive EntryArguments : Bytes → List Bytes → Entry → Prop where
  | entry {word field value rest id fields} :
      id? word = some id → StringArgv.Grammar.Pairs rest fields →
      payloadSize (field :: value :: rest) ≤ maxEntryBytes →
      EntryArguments word (field :: value :: rest) ⟨id, (field, value), fields⟩

inductive AddTrimArguments (tag : Bytes) : List Bytes → Trim → Entry → Prop where
  | maxLen {threshold word count id payload entry} :
      Keyword tag "MAXLEN" → ExactThreshold threshold word → ListArgv.Grammar.Signed word count →
      0 ≤ count → EntryArguments id payload entry →
      AddTrimArguments tag (threshold ++ id :: payload) (.maxLen count.toNat) entry
  | minID {threshold word cutoff id payload entry} :
      Keyword tag "MINID" → ExactThreshold threshold word → id? word = some cutoff →
      EntryArguments id payload entry →
      AddTrimArguments tag (threshold ++ id :: payload) (.minID cutoff) entry

inductive Arguments : Name → List Bytes → Request → Prop where
  | base {name args command} :
      BaseArguments name args command → Arguments name args (.base command)
  | xtrimMaxLen {key tag args word count} :
      Keyword tag "MAXLEN" → ExactThreshold args word → ListArgv.Grammar.Signed word count →
      0 ≤ count → Arguments .xtrim (key :: tag :: args) (.xtrimMaxLen key count.toNat)
  | xtrimMinID {key tag args word cutoff} :
      Keyword tag "MINID" → ExactThreshold args word → id? word = some cutoff →
      Arguments .xtrim (key :: tag :: args) (.xtrimMinID key cutoff)
  | xaddMaxLen {key tag threshold word count id payload entry} :
      Keyword tag "MAXLEN" → ExactThreshold threshold word → ListArgv.Grammar.Signed word count →
      0 ≤ count → EntryArguments id payload entry →
      Arguments .xadd (key :: tag :: (threshold ++ id :: payload)) (.xaddMaxLen key count.toNat entry)
  | xaddMinID {key tag threshold word cutoff id payload entry} :
      Keyword tag "MINID" → ExactThreshold threshold word → id? word = some cutoff →
      EntryArguments id payload entry →
      Arguments .xadd (key :: tag :: (threshold ++ id :: payload)) (.xaddMinID key cutoff entry)
  | xaddNoMkstream {key modifier tag args trim entry} :
      Keyword modifier "NOMKSTREAM" → AddTrimArguments tag args trim entry →
      Arguments .xadd (key :: modifier :: tag :: args) (.xaddNoMkstream key trim entry)
  | xaddBareNoMkstream {key modifier id payload entry} :
      Keyword modifier "NOMKSTREAM" → EntryArguments id payload entry →
      Arguments .xadd (key :: modifier :: id :: payload) (.base (.xadd key entry true))
  | xaddPostNoMkstream {key tag word modifier tail trim entry} :
      Keyword modifier "NOMKSTREAM" → word ≠ ascii "=" →
      AddTrimArguments tag (word :: tail) trim entry →
      Arguments .xadd (key :: tag :: word :: modifier :: tail) (.xaddNoMkstream key trim entry)
  | xaddPostNoMkstreamEq {key tag word modifier tail trim entry} :
      Keyword modifier "NOMKSTREAM" → AddTrimArguments tag (ascii "=" :: word :: tail) trim entry →
      Arguments .xadd (key :: tag :: ascii "=" :: word :: modifier :: tail) (.xaddNoMkstream key trim entry)

end Grammar

inductive Parses : List Bytes → Request → Prop where
  | command {word args name request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

end Silmaril.Servers.Redis.StreamArgv

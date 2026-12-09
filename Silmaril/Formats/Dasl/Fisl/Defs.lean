module

public import Silmaril.Formats.Cbor.Drisl.Cid.Defs
public import Silmaril.Formats.Json.RfcParser

@[expose] public section

namespace Silmaril.Formats.Dasl.Fisl

open Silmaril.Formats
open Silmaril.Formats.Cbor.Drisl

/-! FISL (https://dasl.ing/fisl.html, 2026-12-01).

The indexer and transport are deliberately outside this model.  DID, absolute URL,
and datetime syntax are supplied by a profile because the FISL document delegates
those grammars to DID Core, WHATWG URL, and AT Lexicon. -/

inductive CidKind where
  | dasl
  | bdasl
  deriving DecidableEq, Repr

structure FislCid where
  text : String
  kind : CidKind
  deriving DecidableEq, Repr

def parseCid? (text : String) : Option FislCid :=
  match (Cid.codec .dasl).read? text with
  | some cid =>
      if CidCodec.render (Cid.codec .dasl) cid == text then some ⟨text, .dasl⟩ else none
  | none =>
      match (Cid.codec .bdasl).read? text with
      | some cid =>
          if CidCodec.render (Cid.codec .bdasl) cid == text then some ⟨text, .bdasl⟩ else none
      | none => none

structure Addr where
  url : String
  expires : Option String
  deriving DecidableEq, Repr

structure Location where
  publisher : Option String
  addrs : List Addr
  size : Option Nat
  expires : Option String
  deriving DecidableEq, Repr

structure Profile where
  didValid : String → Bool
  urlValid : String → Bool
  datetimeValid : String → Bool
  datetimeLE : String → String → Bool
  datetimeLT : String → String → Bool

def opaqueProfile : Profile :=
  { didValid := fun _ => true
    urlValid := fun _ => true
    datetimeValid := fun _ => true
    datetimeLE := fun left right => left ≤ right
    datetimeLT := fun left right => left < right }

def validExpiry (profile : Profile) : Option String → Bool
  | none => true
  | some value => profile.datetimeValid value

def validAddr (profile : Profile) (addr : Addr) : Bool :=
  profile.urlValid addr.url && validExpiry profile addr.expires

def validLocation (profile : Profile) (location : Location) : Bool :=
  (location.publisher.map profile.didValid).getD true &&
    !location.addrs.isEmpty && location.addrs.all (validAddr profile) &&
    validExpiry profile location.expires

def validLocations (profile : Profile) (locations : List Location) : Bool :=
  locations.all (validLocation profile)

/-! Effective expiry is the earliest stated value.  The ordering is a profile
parameter because FISL references a datetime grammar whose parser is separate. -/
def effectiveExpiry (profile : Profile) (recordExpiry : Option String) (addr : Addr) : Option String :=
  match recordExpiry, addr.expires with
  | none, value => value
  | value, none => value
  | some record, some address =>
      if profile.datetimeLE record address then some record else some address

def addrLive (profile : Profile) (now : String) (recordExpiry : Option String) (addr : Addr) : Bool :=
  match effectiveExpiry profile recordExpiry addr with
  | none => true
  | some expiry => profile.datetimeLT now expiry

def liveAddrs (profile : Profile) (now : String) (location : Location) : List Addr :=
  location.addrs.filter (addrLive profile now location.expires)

namespace Raw

abbrev Scalar := RfcJsonScalar
abbrev Value := RawJson Scalar

def objectEntries : Value → Option (List (String × Value))
  | .map entries => some entries.toEntries
  | _ => none

def member (entries : List (String × Value)) (name : String) : Option Value :=
  entries.find? (fun entry => entry.1 == name) |>.map Prod.snd

def string? : Value → Option String
  | .scalar (.string value) => some value
  | _ => none

def arrayValues : Value → Option (List Value)
  | .list values => some values.toList
  | _ => none

def natDigits (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: rest =>
      if '0' ≤ c ∧ c ≤ '9' then natDigits (acc * 10 + (c.toNat - '0'.toNat)) rest else none

def natural? : Value → Option Nat
  | .scalar (.number text) =>
      if text.isEmpty then none else natDigits 0 text.toList
  | _ => none

def parseRaw? (text : String) : Option Value := do
  let (raw, rest) ← RfcJson.value? (text.toList.length + 1) text.toList
  if (RfcJson.ws rest).isEmpty then
    match raw.validate with
    | .ok _ => some raw
    | .error _ => none
  else none

def optionalString (entries : List (String × Value)) (name : String) : Option (Option String) :=
  match member entries name with
  | none => some none
  | some value => some (string? value)

def decodeAddr (value : Value) : Option Addr := do
  let entries ← objectEntries value
  let url ← (member entries "url").bind string?
  let expires ← optionalString entries "expires"
  some ⟨url, expires⟩

def decodeLocation (value : Value) : Option Location := do
  let entries ← objectEntries value
  let publisher ← optionalString entries "publisher"
  let addrs ← (member entries "addrs").bind arrayValues
  if addrs.isEmpty then none else
    let addrs ← addrs.mapM decodeAddr
    let size ← match member entries "size" with
      | none => some none
      | some value => some (← natural? value)
    let expires ← optionalString entries "expires"
    some ⟨publisher, addrs, size, expires⟩

def decodeLocations (value : Value) : Option (List Location) := do
  let entries ← objectEntries value
  let values ← (member entries "locations").bind arrayValues
  values.mapM decodeLocation

end Raw

def parseJson? (text : String) : Option (List Location) := do
  Raw.decodeLocations (← Raw.parseRaw? text)

def parseJsonLine (line : String) : Option Location := do
  Raw.decodeLocation (← Raw.parseRaw? line)

def jsonlLines : List Char → List Char → List String → Option (List String)
  | [], current, acc =>
      if current.isEmpty then some acc.reverse else none
  | '\n' :: rest, current, acc =>
      if current.isEmpty then none else jsonlLines rest [] ((String.ofList current) :: acc)
  | c :: rest, current, acc => jsonlLines rest (current ++ [c]) acc

def parseJsonl? (text : String) : Option (List Location) := do
  let lines ← jsonlLines text.toList [] []
  lines.mapM parseJsonLine

inductive ResponseFormat where
  | json
  | jsonl
  deriving DecidableEq, Repr

def parseResponse? : ResponseFormat → String → Option (List Location)
  | .json, text => parseJson? text
  | .jsonl, text => parseJsonl? text

structure LookupRequest where
  cid : FislCid
  format : ResponseFormat
  deriving DecidableEq, Repr

def parseLookupPath? (path : String) : Option LookupRequest := do
  match path.splitOn "/" with
  | ["", "routing", "locations", cid, "json"] =>
      some ⟨← parseCid? cid, .json⟩
  | ["", "routing", "locations", cid, "jsonl"] =>
      some ⟨← parseCid? cid, .jsonl⟩
  | _ => none

def validResponse (profile : Profile) (format : ResponseFormat) (text : String) : Bool :=
  match parseResponse? format text with
  | none => false
  | some locations => validLocations profile locations

end Silmaril.Formats.Dasl.Fisl

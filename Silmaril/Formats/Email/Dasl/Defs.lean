module

public import Silmaril.Crypto.SHA256
public import Silmaril.Formats.Cbor.Drisl.Thms
public import Silmaril.Formats.Dasl.Wire.Defs
public import Silmaril.Formats.Email.Schema.Defs

/-! # CAS email sources and parsed views

A raw CID covers one block containing the original .eml octets. A node CID covers
the canonical CBOR serialization of a DASL node. See the profile grammar in README.md. -/

@[expose] public section

namespace Silmaril.Formats.Email.Dasl

open Silmaril.Formats.Dasl.Wire (Cid IsRawCid IsObjectCid)

abbrev RawCid := { c : Cid // IsRawCid c }
abbrev NodeCid := { c : Cid // IsObjectCid c }

def sha256Cid (codec : UInt8) (allowed : codec = 0x55 ∨ codec = 0x71)
    (bytes : ByteArray) : Cid :=
  let digest := Crypto.SHA256.digest bytes.data.toList
  ⟨1 :: codec :: 0x12 :: 0x20 :: digest, Cbor.Drisl.cidOk_dasl_exact_iff.mpr
    ⟨codec, digest, rfl, allowed, Crypto.SHA256.digest_length _⟩⟩

def RawCid.ofBytes (original : ByteArray) : RawCid :=
  ⟨sha256Cid 0x55 (.inl rfl) original, rfl⟩

def NodeCid.ofBlock (cbor : ByteArray) : NodeCid :=
  ⟨sha256Cid 0x71 (.inr rfl) cbor, rfl⟩

/-- FIPS 180-4 encodes the bit length in 64 bits. -/
def WithinSha256Limit (bytes : ByteArray) : Prop := bytes.size < 2 ^ 61

instance (bytes : ByteArray) : Decidable (WithinSha256Limit bytes) :=
  inferInstanceAs (Decidable (bytes.size < 2 ^ 61))

/-- Retrieval alone supplies no evidence about the octets returned by a block store. -/
def RawCid.Integrity (key : RawCid) (bytes : ByteArray) : Prop :=
  WithinSha256Limit bytes ∧ ofBytes bytes = key

instance (key : RawCid) (bytes : ByteArray) : Decidable (key.Integrity bytes) :=
  inferInstanceAs (Decidable (WithinSha256Limit bytes ∧ _))

abbrev RawReader := RawCid → Option ByteArray

/-- Only return the bytes of a present, verified raw block. -/
def RawCid.resolve? (key : RawCid) (read : RawReader) : Option ByteArray :=
  (read key).filter (fun bytes => decide (key.Integrity bytes))

/-- Decoded address and body text, signed POSIX seconds, and no extension fields. -/
abbrev Core := Schema.MessageCore String Int64 String
abbrev Headers := Schema.Headers String Unit
abbrev Mail := Schema.Message String Int64 String Unit

inductive BodyPolicy where
  | preserve | lf
  deriving DecidableEq, Repr

/-- CRLF is consumed as a pair. A lone CR also denotes one line break. -/
def lfChars : List Char → List Char
  | '\r' :: '\n' :: rest | '\r' :: rest => '\n' :: lfChars rest
  | c :: rest => c :: lfChars rest
  | [] => []

/-- Changes only line endings in the already-decoded body. -/
def BodyPolicy.apply : BodyPolicy → String → String
  | .preserve, text => text
  | .lf, text => String.ofList (lfChars text.toList)

inductive Detail where
  | core | structured
  deriving DecidableEq, Repr

inductive Metadata where
  | core (value : Core)
  | structured (value : Mail)
  deriving DecidableEq, Repr

def Metadata.detail : Metadata → Detail
  | .core _ => .core
  | .structured _ => .structured

def Metadata.toCore : Metadata → Core
  | .core c => c
  | .structured m => m.core

structure Parsed where
  bodyPolicy : BodyPolicy
  metadata : Metadata
  deriving DecidableEq, Repr

/-- The wire adapter supplies a semantic message. Both profiles retain author order,
UTC seconds and body text. The structured profile also retains every modeled header. -/
def Parsed.project (level : Detail) (policy : BodyPolicy) (m : Mail) : Parsed :=
  let core := { m.core with body := policy.apply m.core.body }
  ⟨policy, match level with
           | .core => .core core
           | .structured => .structured { m with core }⟩

/-- Forget structured headers while preserving the stored body and its policy. -/
def Parsed.toCore (view : Parsed) : Parsed := ⟨view.bodyPolicy, .core view.metadata.toCore⟩

/-- A later parser can instantiate this relation with its accepted bytes and
interpretation of addresses, dates, MIME text and header fields. -/
abbrev ParseRelation := ByteArray → Mail → Prop

def Parsed.FaithfulTo (p : Parsed) (parses : ParseRelation) (source : ByteArray) : Prop :=
  ∃ m, parses source m ∧ project p.metadata.detail p.bodyPolicy m = p

structure WithRaw where
  parsed : Parsed
  raw : RawCid
  deriving DecidableEq

inductive Object where
  | bare (raw : RawCid)
  | parsed (view : Parsed)
  | parsedRaw (both : WithRaw)
  deriving DecidableEq

def Object.raw? : Object → Option RawCid
  | .bare key => some key
  | .parsed _ => none
  | .parsedRaw both => some both.raw

def Object.parsed? : Object → Option Parsed
  | .bare _ => none
  | .parsed p => some p
  | .parsedRaw both => some both.parsed

/-- Recover the claimed original octets by following the raw link and hashing the
bytes returned. Equality to a particular source is byte-for-byte equality. -/
def Object.ExactSource (obj : Object) (read : RawReader) (original : ByteArray) : Prop :=
  obj.raw?.bind (fun key => key.resolve? read) = some original

/-- Both observations must hold for the same bytes. -/
def WithRaw.Faithful (both : WithRaw) (read : RawReader) (parses : ParseRelation) : Prop :=
  ∃ source, (Object.parsedRaw both).ExactSource read source ∧ both.parsed.FaithfulTo parses source

end Silmaril.Formats.Email.Dasl

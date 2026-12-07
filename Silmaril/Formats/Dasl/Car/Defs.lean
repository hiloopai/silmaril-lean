module

public import Silmaril.Formats.Car.Defs
public import Silmaril.Formats.Dasl.Wire.Profile.Defs
public import Silmaril.Crypto.SHA256.Defs

/-! # DASL CARv1 adapter

The CAR parser is generic over CID representations. This adapter fixes the CID profile to DASL
and supplies the standard SHA-256 verifier for the two DASL codecs. The verifier checks the CID
envelope and digest bytes before a block is admitted to the checked CAS. It does not claim a
cryptographic collision theorem.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.Car

open Silmaril.Formats.Car

abbrev Cid := Silmaril.Formats.Cbor.Drisl.Cid .dasl
abbrev Bytes := List UInt8
abbrev File := Silmaril.Formats.Car.File Cid
abbrev Block := Silmaril.Formats.Car.Block Cid
abbrev Store := Silmaril.Containers.Cas.Store Cid Bytes

def codec : Silmaril.Formats.Cbor.Drisl.CidCodec Cid :=
  Silmaril.Formats.Cbor.Drisl.Cid.codec .dasl

def parse? (bytes : Bytes) : Option File := Silmaril.Formats.Car.parse? codec bytes

def digest (cid : Cid) : Option Bytes :=
  match cid.val with
  | 0x01 :: _ :: 0x12 :: 0x20 :: digest => some digest
  | _ => none

def sha256Verify (cid : Cid) (bytes : Bytes) : Bool :=
  match digest cid with
  | some expected => expected.length = 32 && Silmaril.Crypto.sha256 bytes == expected
  | none => false

def checkedIndex (file : File) : Store := file.checkedIndex sha256Verify

def parseChecked? (bytes : Bytes) : Option Store := do
  let file ← parse? bytes
  pure (checkedIndex file)

end Silmaril.Formats.Dasl.Car

end

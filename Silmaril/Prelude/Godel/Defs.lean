module

public import Mathlib.Data.Nat.Pairing
public import Silmaril.Prelude.Bytes.Digits.Thms

/-! A total encoder with an executable, option-valued decoder. -/

@[expose] public section

namespace Silmaril.Godel

universe u v w

/-- A coding of syntax `α` in `Code`. Decoding succeeds on every encoded value.
A decoder may accept additional representations unless a canonicality law is given. -/
structure Codec (α : Type u) (Code : Type v) where
  encode : α → Code
  decode? : Code → Option α
  decode_encode (a : α) : decode? (encode a) = some a

attribute [simp] Codec.decode_encode

namespace Codec

/-- Composition sends an outer decoding failure directly to the caller. -/
def comp {α : Type u} {β : Type v} {γ : Type w}
    (inner : Codec α β) (outer : Codec β γ) : Codec α γ where
  encode a := outer.encode (inner.encode a)
  decode? c := (outer.decode? c).bind inner.decode?
  decode_encode a := by simp

/-- Restrict a decoder to the exact image of its encoder by checking the re-encoding. -/
def canonical {α : Type u} {Code : Type v} [DecidableEq Code]
    (codec : Codec α Code) : Codec α Code where
  encode := codec.encode
  decode? c := do
    let a ← codec.decode? c
    if codec.encode a = c then some a else none
  decode_encode a := by simp

end Codec

/-- Mathlib's square-shell pairing of natural numbers. -/
def natPair : Codec (Nat × Nat) Nat where
  encode n := Nat.pair n.1 n.2
  decode? n := some (Nat.unpair n)
  decode_encode n := congrArg some (Nat.unpair_pair n.1 n.2)

/-- Minimal unsigned base-256 little-endian bytes. Zero uses the single byte `0`. -/
def natToBytes (n : Nat) : List UInt8 :=
  KBytes.unpack (n.log2 / 8 + 1) n

/-- Read a complete canonical little-endian natural. Empty and overlong inputs fail. -/
def natFromBytes? (bytes : List UInt8) : Option Nat :=
  let n := KBytes.leVal bytes
  if natToBytes n = bytes then some n else none

end Silmaril.Godel

module

public import Silmaril.Machine.BPF.BTF.Graph

/-! Shared byte order, word and counted-record codecs for ELF BTF sections. -/

@[expose] public section

namespace Silmaril.Machine.BPF.BTF

inductive Endian where
  | le | be
  deriving Repr, DecidableEq

namespace Wire

abbrev Words := List Nat
abbrev Reader (σ α : Type) := List σ → Option (α × List σ)

def readMany {σ α : Type} (read : Reader σ α) : Nat → Reader σ (List α)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
    let (a, rest) ← read xs
    let (as, tail) ← readMany read n rest
    return (a :: as, tail)

/-- Fuel starts at the word count. Each BTF record consumes at least one word. -/
def readAll {α : Type} (read : Reader Nat α) : Nat → Words → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, x :: xs => do
    let (a, rest) ← read (x :: xs)
    return a :: (← readAll read fuel rest)

def putWord (e : Endian) (w : Nat) : Bytes :=
  let a := w.toUInt8
  let b := (w / 256).toUInt8
  let c := (w / 0x10000).toUInt8
  let d := (w / 0x1000000).toUInt8
  match e with
  | .le => [a, b, c, d]
  | .be => [d, c, b, a]

def joinWord (a b c d : UInt8) : Nat :=
  a.toNat + 256 * b.toNat + 0x10000 * c.toNat + 0x1000000 * d.toNat

def getWord (e : Endian) : Reader UInt8 Nat
  | a :: b :: c :: d :: rest =>
    some ((match e with | .le => joinWord a b c d | .be => joinWord d c b a), rest)
  | _ => none

def putWords (e : Endian) (ws : Words) : Bytes := ws.flatMap (putWord e)

def wordsFit (ws : Words) : Bool := ws.all (· < 0x100000000)

def preamble : Endian → Bytes
  | .le => [0x9f, 0xeb, 1, 0]
  | .be => [0xeb, 0x9f, 1, 0]

def getPreamble : Reader UInt8 Endian
  | 0x9f :: 0xeb :: 1 :: 0 :: xs => some (.le, xs)
  | 0xeb :: 0x9f :: 1 :: 0 :: xs => some (.be, xs)
  | _ => none

end Wire
end Silmaril.Machine.BPF.BTF

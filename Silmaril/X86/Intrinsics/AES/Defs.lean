module

public import Silmaril.X86.Datatype.Packed.Defs

/-! AES register values. FIPS 197 byte (row r, column c) occupies bits
8(4c+r) through 8(4c+r)+7. The key is already expanded. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.AES

open Datatype

abbrev Block := BitVec 128
abbrev State := Fin 16 → UInt8

theorem bytes : Packed 128 8 := ⟨by decide, by decide⟩

def read (x : Block) : State := bytes.toBytes .little x
def write (x : State) : Block := bytes.ofBytes .little x

/-- FIPS 197 Tables 4 and 6. The leftmost byte is column zero. -/
def subByte (inverse : Bool) (x : UInt8) : UInt8 :=
  let row : Nat := match inverse, x.toNat / 16 with
    | false, 0 => 0x637c777bf26b6fc53001672bfed7ab76
    | false, 1 => 0xca82c97dfa5947f0add4a2af9ca472c0
    | false, 2 => 0xb7fd9326363ff7cc34a5e5f171d83115
    | false, 3 => 0x04c723c31896059a071280e2eb27b275
    | false, 4 => 0x09832c1a1b6e5aa0523bd6b329e32f84
    | false, 5 => 0x53d100ed20fcb15b6acbbe394a4c58cf
    | false, 6 => 0xd0efaafb434d338545f9027f503c9fa8
    | false, 7 => 0x51a3408f929d38f5bcb6da2110fff3d2
    | false, 8 => 0xcd0c13ec5f974417c4a77e3d645d1973
    | false, 9 => 0x60814fdc222a908846eeb814de5e0bdb
    | false, 10 => 0xe0323a0a4906245cc2d3ac629195e479
    | false, 11 => 0xe7c8376d8dd54ea96c56f4ea657aae08
    | false, 12 => 0xba78252e1ca6b4c6e8dd741f4bbd8b8a
    | false, 13 => 0x703eb5664803f60e613557b986c11d9e
    | false, 14 => 0xe1f8981169d98e949b1e87e9ce5528df
    | false, _ => 0x8ca1890dbfe6426841992d0fb054bb16
    | true, 0 => 0x52096ad53036a538bf40a39e81f3d7fb
    | true, 1 => 0x7ce339829b2fff87348e4344c4dee9cb
    | true, 2 => 0x547b9432a6c2233dee4c950b42fac34e
    | true, 3 => 0x082ea16628d924b2765ba2496d8bd125
    | true, 4 => 0x72f8f66486689816d4a45ccc5d65b692
    | true, 5 => 0x6c704850fdedb9da5e154657a78d9d84
    | true, 6 => 0x90d8ab008cbcd30af7e45805b8b34506
    | true, 7 => 0xd02c1e8fca3f0f02c1afbd0301138a6b
    | true, 8 => 0x3a9111414f67dcea97f2cfcef0b4e673
    | true, 9 => 0x96ac7422e7ad3585e2f937e81c75df6e
    | true, 10 => 0x47f11a711d29c5896fb7620eaa18be1b
    | true, 11 => 0xfc563e4bc6d279209adbc0fe78cd5af4
    | true, 12 => 0x1fdda8338807c731b11210592780ec5f
    | true, 13 => 0x60517fa919b54a0d2de57a9f93c99cef
    | true, 14 => 0xa0e03b4dae2af5b0c8ebbb3c83539961
    | true, _ => 0x172b047eba77d626e169146355210c7d
  UInt8.ofNat (row >>> (8 * (15 - x.toNat % 16)))

/-- Multiplication by X modulo X⁸+X⁴+X³+X+1. -/
def twice (x : UInt8) : UInt8 :=
  (x <<< 1) ^^^ (if x &&& 0x80 == 0 then 0 else 0x1b)

/-- First row of the forward (2,3,1,1) or inverse (14,11,13,9) matrix. -/
def mixRow (inverse : Bool) (a b c d : UInt8) : UInt8 :=
  let four := fun x => twice (twice x)
  let eight := fun x => twice (four x)
  if inverse then
    (eight a ^^^ four a ^^^ twice a) ^^^ (eight b ^^^ twice b ^^^ b) ^^^
    (eight c ^^^ four c ^^^ c) ^^^ (eight d ^^^ d)
  else twice a ^^^ (twice b ^^^ b) ^^^ c ^^^ d

def shiftIndex (inverse : Bool) (i : Fin 16) : Fin 16 :=
  let offset := 4 * (i.val % 4)
  Fin.ofNat 16 (i.val + if inverse then 16 - offset else offset)

def columnIndex (i : Fin 16) (k : Nat) : Fin 16 :=
  Fin.ofNat 16 (4 * (i.val / 4) + (i.val + k) % 4)

def mix (inverse : Bool) (s : State) : State := fun i =>
  mixRow inverse (s i) (s (columnIndex i 1)) (s (columnIndex i 2)) (s (columnIndex i 3))

def addKey (s k : State) : State := fun i => s i ^^^ k i

/-- Byte-state specification in SubBytes, ShiftRows, MixColumns, AddRoundKey order.
Decryption uses the equivalent inverse cipher with an inverse-mixed middle key. -/
def roundSpec (inverse last : Bool) (s key : State) : State :=
  let sub := subByte inverse ∘ s
  let shifted := sub ∘ shiftIndex inverse
  addKey (if last then shifted else mix inverse shifted) key

/-- Intel's ordering applies the permutation before substitution. -/
def round (inverse last : Bool) (x key : Block) : Block :=
  let shifted := read x ∘ shiftIndex inverse
  let sub := subByte inverse ∘ shifted
  write (addKey (if last then sub else mix inverse sub) (read key))

def aesenc := round false false
def aesenclast := round false true
def aesdec := round true false
def aesdeclast := round true true
def aesimc (key : Block) : Block := write (mix true (read key))

/-- Output words 0,1 use input word 1. Words 2,3 use word 3.
Odd output words rotate the substituted bytes and XOR RCON into byte zero. -/
def aeskeygenassist (x : Block) (rc : UInt8) : Block := write fun i =>
  let rotate := i.val / 4 % 2
  let src := 8 * (i.val / 8) + 4 + (i.val + rotate) % 4
  subByte false (read x (Fin.ofNat 16 src)) ^^^ (if i.val % 8 = 4 then rc else 0)

/-- VAESENC, VAESENCLAST, VAESDEC, VAESDECLAST. Each block gets its own key.
Only 128, 256 and 512 total bits correspond to register forms. -/
def wide {n : Nat} (p : Packed n 128) (inverse last : Bool) (x key : BitVec n) : BitVec n :=
  p.pack fun i => round inverse last (p.get x i) (p.get key i)

end Silmaril.X86.Intrinsics.AES

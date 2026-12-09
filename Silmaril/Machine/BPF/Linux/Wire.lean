module

public import Silmaril.Machine.BPF.ISA.Defs

/-! A Linux v6.18 wire profile extending ISA.Extended's linux618 profile.
The existing decoder has priority. Each additional instruction occupies one slot. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Linux
open ISA
open ISA.Extended (Raw Features KfuncId validReg)

inductive Direction where
  | toArena | toUser
  deriving DecidableEq, Repr

inductive Extra where
  | acquire (size : Size) (dst base : Reg) (off : Off)
  | release (size : Size) (base src : Reg) (off : Off)
  | cast (dir : Direction) (dst src : Reg)
  | mayGoto (off : Off)
  deriving DecidableEq, Repr

inductive Insn (H K : Type) where
  | base (i : ISA.Extended.Insn H K)
  | extra (i : Extra)
  deriving DecidableEq, Repr

abbrev Concrete := Insn Imm KfuncId
abbrev Program (H K : Type) := List (Insn H K)

def Insn.slots {H K} : Insn H K → Nat
  | .base i => i.slots
  | .extra _ => 1

def embed {H K} (p : List (ISA.Extended.Insn H K)) : Program H K := p.map Insn.base

/-- As in ISA, register scope is structural. Writability is checked during execution. -/
def Extra.wellFormed (f : Features) : Extra → Bool
  | .acquire _ d s _ | .release _ d s _ => f.atomics && validReg d && validReg s
  | .cast _ d s => validReg d && validReg s
  | .mayGoto _ => true

def wellFormed (f : Features) : Concrete → Bool
  | .base i => ISA.Extended.wellFormed .linux618 f i
  | .extra i => i.wellFormed f

def Extra.encode : Extra → Raw
  | .acquire z d s off => ⟨.ofNat 8 (0xc3 + ISA.Extended.sizeCode z), d, s, off, 0x100⟩
  | .release z d s off => ⟨.ofNat 8 (0xc3 + ISA.Extended.sizeCode z), d, s, off, 0x110⟩
  | .cast .toArena d s => ⟨0xbf, d, s, 1, 1⟩
  | .cast .toUser d s => ⟨0xbf, d, s, 1, 0x10000⟩
  | .mayGoto off => ⟨0xe5, 0, 0, off, 0⟩

/-- Unchecked candidate. Re-encoding in `decode` enforces exact tags and reserved bits. -/
def Extra.candidate (r : Raw) : Option Extra :=
  match r.code.toNat with
  | 0xc3 | 0xcb | 0xd3 | 0xdb =>
    let z := ISA.Extended.Dispatch.sizeFrom (r.code.toNat / 8 % 4)
    if r.imm = 0x100 then some (.acquire z r.dst r.src r.off)
    else some (.release z r.dst r.src r.off)
  | 0xbf => some (.cast (if r.imm = 1 then .toArena else .toUser) r.dst r.src)
  | 0xe5 => some (.mayGoto r.off)
  | _ => none

def encode : Concrete → List Raw
  | .base i => ISA.Extended.encode i
  | .extra i => [i.encode]

def decode (f : Features) (rs : List Raw) : Option Concrete := do
  if let some i := ISA.Extended.decode .linux618 f rs then return .base i
  let [r] := rs | none
  let i ← Extra.candidate r
  if i.wellFormed f ∧ i.encode = r then some (.extra i) else none

def encodeProgram (p : List Concrete) : List Raw := p.flatMap encode

/-- A wide prefix always consumes a continuation. Never resynchronize on an error. -/
def decodeProgram (f : Features) : List Raw → Option (List Concrete)
  | [] => some []
  | r :: rs =>
    if r.code = 0x18 then
      match rs with
      | [] => none
      | s :: rest => do
        let i ← decode f [r, s]
        return i :: (← decodeProgram f rest)
    else do
      let i ← decode f [r]
      return i :: (← decodeProgram f rs)

def toBytes (e : Endian) (p : List Concrete) : List Byte :=
  Wire.write ((encodeProgram p).map (Raw.pack e))

def fromBytes (e : Endian) (f : Features) (bs : List Byte) : Option (List Concrete) := do
  let ss ← Wire.read bs
  decodeProgram f (ss.map (Raw.unpack e))

end Silmaril.Machine.BPF.Linux

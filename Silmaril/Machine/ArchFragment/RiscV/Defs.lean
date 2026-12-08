module

public import Silmaril.Machine.ArchFragment.Arch.Thms
public import Silmaril.Machine.RiscV.Ext.Instr.Defs

/-!
# RV64I register-only instructions as an architecture fragment

Three RV64I instructions on typed register footprints, through the generic API of
`ArchFragment.Arch` over `Machine/RegisterLayout`: `ADD rd, rs1, rs2`, `ADDI rd, rs1, imm` and
the word form `ADDW rd, rs1, rs2`. The values come from the existing local RV64 model
(`Silmaril.RiscV`, `Silmaril.RiscV.Ext`, through their public headers): `RegOp.eval .add`,
`ImmOp.eval .add` and `Ext.RegWOp.eval .add`. `Thms.lean` proves that the framed steps are
exactly `Ext.Compute.step` with the PC left alone.

## Layout

The whole state is `RiscV.State`. Its schema (`schema`, a `Finmap` of names to kinds) has the 32
integer registers `x0`–`x31` as names (`Reg = BitVec 5`) and one kind, 64-bit words; `fields`
embeds it. The PC is outside the schema, so it is untouched by every step (sequential PC
advance is `Ext.Compute.step`'s, and belongs to a control-flow fragment). A footprint is a
`RegisterLayout.Footprint` of the schema, given by a predicate on register numbers.

## x0

`x0` reads as zero and ignores writes (`RiscV.State.read`, `RiscV.State.write`). It is never in a
footprint (`footprint_zero`): an operand `x0` reads zero without storage (`readReg`), and a
destination `x0` is not written (`writeReg`). So `ADD x0, x1, x2` has footprint `{x1, x2}` and
changes nothing. The backing slot of `x0` in `RiscV.State.regs` is unobservable and untouched.

## Not here

Memory, loads and stores, branches, `JAL`/`JALR`, the M extension, RV-F/D, traps, CSRs and
decoding.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.RiscV

open Silmaril.RiscV (Reg Word)

/-- The single register kind of RV64I: 64-bit words. -/
abbrev Kind : Type := Unit

/-- The register schema: the 32 integer registers, all words. -/
abbrev schema : Schema where
  Key := Reg
  Kind := Kind
  V _ := Word
  kindOf _ := ()
  keys := (List.finRange 32).map BitVec.ofFin
  nodup := List.Nodup.map (fun _ _ h => congrArg BitVec.toFin h) (List.nodup_finRange 32)
  complete r := List.mem_map.2 ⟨r.toFin, List.mem_finRange _, rfl⟩

/-- The schema's registers in the state; the PC is outside them. -/
def fields : RegisterFrame Silmaril.RiscV.State (∀ k, schema.Val k) where
  get s := s.regs
  put s f := { s with regs := f }
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

/-- Typed instruction ids. -/
inductive InstId where
  /-- `ADD rd, rs1, rs2` (OP, funct3 000, funct7 0000000). -/
  | add (rd rs1 rs2 : Reg)
  /-- `ADDI rd, rs1, imm` (OP-IMM, funct3 000), with the 12-bit immediate sign-extended. -/
  | addi (rd rs1 : Reg) (imm : BitVec 12)
  /-- `ADDW rd, rs1, rs2` (OP-32, funct3 000, funct7 0000000): 32-bit sum, sign-extended. -/
  | addw (rd rs1 rs2 : Reg)
  deriving DecidableEq, Repr

namespace InstId

/-- The destination register. -/
def dest : InstId → Reg
  | .add rd _ _ | .addi rd _ _ | .addw rd _ _ => rd

/-- The register operands, sources and destination. -/
def operands : InstId → Reg → Bool
  | .add rd rs1 rs2, r | .addw rd rs1 rs2, r => r == rd || r == rs1 || r == rs2
  | .addi rd rs1 _, r => r == rd || r == rs1

/-- The footprint: the operands other than `x0`. -/
def footprint (i : InstId) (r : Reg) : Bool := r != 0#5 && i.operands r

/-- The value written, given an architectural read of the registers. -/
def value : InstId → (Reg → Word) → Word
  | .add _ rs1 rs2, rd => Silmaril.RiscV.RegOp.eval .add (rd rs1) (rd rs2)
  | .addi _ rs1 imm, rd => Silmaril.RiscV.ImmOp.eval .add (rd rs1) imm
  | .addw _ rs1 rs2, rd => Silmaril.RiscV.Ext.RegWOp.eval .add (rd rs1) (rd rs2)

/-- The instruction in the existing local model. -/
def toCompute : InstId → Silmaril.RiscV.Ext.Compute
  | .add rd rs1 rs2 => .base (.reg .add rd rs1 rs2)
  | .addi rd rs1 imm => .base (.imm .add rd rs1 imm)
  | .addw rd rs1 rs2 => .regW .add rd rs1 rs2

end InstId

/-- An architectural read on the storage of a footprint: a register the footprint does not name
reads zero. On the operands of an instruction this is exactly `x0` reading zero. -/
def readReg {F : Reg → Bool} (l : schema.Storage F) (r : Reg) : Word :=
  if h : F r = true then l ⟨r, h⟩ else 0

/-- An architectural write on the storage of a footprint: a register the footprint does not name
is not written. On the destination of an instruction this is exactly `x0` ignoring writes. -/
def writeReg {F : Reg → Bool} (l : schema.Storage F) (r : Reg) (v : Word) :
    schema.Storage F :=
  if h : F r = true then Function.update l ⟨r, h⟩ v else l

/-- The step of an instruction on its footprint. -/
def step (i : InstId) (l : schema.Storage i.footprint) :
    schema.Storage i.footprint :=
  writeReg l i.dest (i.value (readReg l))

/-- RV64I `ADD`, `ADDI` and `ADDW` as a total architecture fragment. -/
abbrev arch : Arch Id where
  schema := schema
  State := Silmaril.RiscV.State
  fields := fields
  Inst := InstId
  footprint := InstId.footprint
  step := step

end Silmaril.Machine.ArchFragment.RiscV

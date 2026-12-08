module

public import Silmaril.Machine.ArchFragment.Arch.Thms
public import Silmaril.X86.Semantics
public import Silmaril.X86.Features.Embed
public import Silmaril.X86.Features.Ext.Avx.Extension
public import Silmaril.X86.Features.Ext.X87.Semantics

/-!
# x86-64 register-only instructions as an architecture fragment

Five single x86-64 instructions on typed register footprints, through the generic API of
`ArchFragment.Arch` over `Machine/RegisterLayout`, all on one carrier: the extended user state
`X86.Features.State`.
`Thms.lean` proves that each framed step is the existing model's semantics, where one exists.

| Id | Instruction | Footprint | Existing semantics |
| --- | --- | --- | --- |
| `add d s` | `ADD r/m64, r64` (`REX.W 01 /r`), register-direct | `gpr d`, `gpr s`, `flags` | `X86.Instr.exec` |
| `addss d s` | legacy-SSE `ADDSS xmm1, xmm2` (`F3 0F 58 /r`) | `zmm d`, `zmm s`, `mxcsr` | `Features.floatExt` (`X86.Float`) |
| `vpxor256 d a b` | `VPXOR ymm1, ymm2, ymm3` (`VEX.256.66.0F.WIG EF /r`) | `zmm d`, `zmm a`, `zmm b` | `Features.Avx.exec` |
| `vpxordZ d a b` | unmasked `VPXORD zmm1, zmm2, zmm3` (`EVEX.512.66.0F.W0 EF /r`) | `zmm d`, `zmm a`, `zmm b` | none (written here from the SDM) |
| `fchs` | `FCHS` (`D9 E0`) | `x87` | `Features.Fpu.exec` |

## Layout

The schema (`schema`, a `Finmap` from `Key` to `Kind`) has one name per architectural storage
cell: the sixteen 64-bit general-purpose registers (kind `word`), the six arithmetic flags (one
cell, `X86.Flags`), the 32 ZMM registers of 512 bits, the eight 64-bit opmask registers, MXCSR
and the x87 state (one cell, `Features.X87`). `fields` embeds it in `Features.State`; RIP and
the FS base are outside it, so every step here leaves them alone (RIP advance belongs to
retirement, see `retire`). Footprints are `RegisterLayout.Footprint`s of the schema.

Overlapping views are not names of the schema:

* XMMi and YMMi are the aliases `xmmAlias i`, `ymmAlias i`: `RegisterLayout.view`s of the one
  cell `zmm i` through the lawful lenses `xmmLow`, `ymmLow` (bits 127:0 and 255:0;
  `Features.State.xmm`, `ymm`). A legacy-SSE write is a put through `xmmLow` (it keeps bits
  511:128). A VEX.256 write zeroes bits 511:256, so it is not a put through `ymmLow` but a step
  on the whole cell. Either way the instruction's footprint has the whole 512-bit cell;
  treating XMM, YMM and ZMM as disjoint storage would be wrong.
* EAX, AX and AL are views of the `gpr` cell of RAX (`Ext.Sz.read`, `Ext.writeByte`). A 32-bit
  write zero-extends into the whole cell, so it too is a step on the cell, not a lens.

## Outcomes

Steps have outcomes in `Except Features.Fault`: `#XM` (`simdException`) for an unmasked SIMD
floating-point exception, `#MF` (`x87Exception`) for a pending unmasked x87 exception. Nothing
here is undefined behaviour and nothing is `unmodeled`: `fchs_exec` shows that FCHS never
reaches the model's `unmodeled` case. `ADD`, `VPXOR` and `VPXORD` always succeed.

## x87

ST(i) is the physical register `TOP + i`, so the slot FCHS writes depends on TOP. The static
footprint is therefore the whole x87 cell (TOP and the condition codes live in the status
word, the tags in the tag word); `fchsX87_regs` is the dynamic statement that only the
physical slot of ST(0) can change. No IEEE claim is made for x87 values.

## AVX-512

The model has ZMM and opmask state and AVX-512 features, but no EVEX semantics. `vpxordZ` is
one register-only form written here from the Intel SDM (Vol. 2C, "PXOR"): EVEX.512 with no
writemask (`EVEX.aaa = 000`, so k0 means no masking and no opmask register is read) computes
`DEST[511:0] ← SRC1[511:0] XOR SRC2[511:0]`. Its operands may be any of ZMM0–ZMM31. Excluded:
merge- and zero-masked forms (which read k1–k7 and would need the `k` keys), the EVEX.128 and
EVEX.256 forms (which zero bits 511:128 or 511:256), the memory and `{1to16}` broadcast forms,
decoding, and feature or `#UD` checks.

## Not here

Memory operands, instruction fetch and decoding, RIP-relative effects, feature checks and
x87 transcendental instructions.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86

open Silmaril.X86 (Reg Word Flags XReg AluOp)
open Silmaril.X86.Features (State VReg KReg X87 Fault Result)
open Silmaril.X86.Features.Avx (vreg)
open Silmaril.X86.Float (MXCSR lane setLane signal)
open Silmaril.Process (Memory)

/-- The keys of the backing schema: one per architectural storage cell. -/
inductive Key where
  /-- A 64-bit general-purpose register. -/
  | gpr (r : Reg)
  /-- The six arithmetic status flags. -/
  | flags
  /-- A 512-bit vector register; XMMi and YMMi are views of its low bits. -/
  | zmm (i : VReg)
  /-- A 64-bit opmask register. -/
  | k (i : KReg)
  /-- MXCSR. -/
  | mxcsr
  /-- The x87 FPU state: physical registers, status (with TOP), control and tag words. -/
  | x87
  deriving DecidableEq

/-- Register kinds. -/
inductive Kind where
  | word | flags | vec512 | mask | mxcsr | x87
  deriving DecidableEq

/-- The values of each kind. -/
@[reducible] def V : Kind → Type
  | .word => Word
  | .flags => Flags
  | .vec512 => BitVec 512
  | .mask => BitVec 64
  | .mxcsr => MXCSR
  | .x87 => X87

/-- The kind of each cell. -/
@[reducible] def kindOf : Key → Kind
  | .gpr _ => .word
  | .flags => .flags
  | .zmm _ => .vec512
  | .k _ => .mask
  | .mxcsr => .mxcsr
  | .x87 => .x87

/-- The values of each cell. -/
abbrev Val (k : Key) : Type := V (kindOf k)

/-- The sixteen general-purpose registers. -/
def gprs : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- Every cell, once. -/
def keys : List Key :=
  gprs.map .gpr ++ [.flags] ++ (List.finRange 32).map .zmm ++ (List.finRange 8).map .k ++
    [.mxcsr, .x87]

theorem mem_keys : ∀ k, k ∈ keys
  | .gpr r => by cases r <;> decide
  | .zmm i => by simp [keys]
  | .k i => by simp [keys]
  | .flags | .mxcsr | .x87 => by decide

/-- The register schema of the five instructions' state. -/
abbrev schema : Schema where
  Key := Key
  Kind := Kind
  V := V
  kindOf := kindOf
  keys := keys
  nodup := by decide
  complete := mem_keys

/-- The schema's cells in the extended state; RIP and the FS base are outside them. -/
def fields : RegisterFrame State (∀ k, schema.Val k) where
  get s
    | .gpr r => s.core.regs r
    | .flags => s.core.flags
    | .zmm i => s.zmm i
    | .k i => s.k i
    | .mxcsr => s.mxcsr
    | .x87 => s.x87
  put s f :=
    { s with
      core := { s.core with regs := fun r => f (.gpr r), flags := f .flags }
      zmm := fun i => f (.zmm i)
      k := fun i => f (.k i)
      mxcsr := f .mxcsr
      x87 := f .x87 }
  get_put _ _ := funext fun k => by cases k <;> rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

/-! ## Aliases -/

/-- The low `m` bits of an `n + m`-bit value, as a lawful lens: a put keeps the high `n` bits. -/
def lowLens (n m : Nat) : RegisterFrame (BitVec (n + m)) (BitVec m) where
  get w := w.extractLsb' 0 m
  put w v := w.extractLsb' m n ++ v
  get_put _ v := Silmaril.X86.Features.extractLsb'_zero_append _ v
  put_get w := Silmaril.X86.Features.extractLsb'_append_extractLsb' w
  put_put w _ _ := by rw [Silmaril.X86.Features.extractLsb'_append_high]

/-- XMM in ZMM: bits 127:0; a put keeps bits 511:128, as a legacy-SSE write does. -/
abbrev xmmLow : RegisterFrame (BitVec 512) (BitVec 128) := lowLens 384 128

/-- YMM in ZMM: bits 255:0; a put keeps bits 511:256 (a VEX.256 write does not). -/
abbrev ymmLow : RegisterFrame (BitVec 512) (BitVec 256) := lowLens 256 256

/-- The alias XMMi of the schema cell `zmm i`. -/
def xmmAlias (i : VReg) := schema.viewAt (.zmm i) xmmLow

/-- The alias YMMi of the schema cell `zmm i`. -/
def ymmAlias (i : VReg) := schema.viewAt (.zmm i) ymmLow

/-- Typed instruction ids. -/
inductive InstId where
  /-- `ADD d, s` with 64-bit operands, register-direct. -/
  | add (d s : Reg)
  /-- Legacy-SSE `ADDSS d, s`, register form. -/
  | addss (d s : XReg)
  /-- `VPXOR d, a, b` with VEX.L = 1 (YMM); register numbers as in the VEX encoding. -/
  | vpxor256 (d a b : BitVec 4)
  /-- Unmasked `VPXORD d, a, b` with EVEX.L'L = 10 (ZMM). -/
  | vpxordZ (d a b : VReg)
  /-- `FCHS`. -/
  | fchs
  deriving DecidableEq

/-- The keys each instruction reads or writes. -/
def footprint : InstId → Key → Bool
  | .add d s, k => k == .gpr d || k == .gpr s || k == .flags
  | .addss d s, k => k == .zmm d.toV || k == .zmm s.toV || k == .mxcsr
  | .vpxor256 d a b, k =>
    k == .zmm (vreg d) || k == .zmm (vreg a) || k == .zmm (vreg b)
  | .vpxordZ d a b, k => k == .zmm d || k == .zmm a || k == .zmm b
  | .fchs, k => k == .x87

/-- The storage of an instruction's footprint. -/
abbrev Regs (i : InstId) : Type := schema.Storage (footprint i)

/-! ## The steps -/

section Steps

open Silmaril.X86.Features.Fpu Silmaril.X86.Features.Fpu.X87Ops

/-- `ADD d, s`: `d ← d + s` modulo 2^64, with the six flags of the addition
(`AluOp.result .add`, `AluOp.flags .add`, i.e. `addFlags`). -/
def addStep (d s : Reg) (l : Regs (.add d s)) : Except Fault (Regs (.add d s)) :=
  let x : Word := l ⟨.gpr d, by simp [footprint]⟩
  let y : Word := l ⟨.gpr s, by simp [footprint]⟩
  .ok (Function.update (Function.update l ⟨.gpr d, by simp [footprint]⟩ (AluOp.add.result x y))
    ⟨.flags, by simp [footprint]⟩ (AluOp.add.flags x y))

/-- Legacy-SSE `ADDSS d, s`: the binary32 sum of the low lanes in MXCSR's profile
(`Float.Scalar.binary`, i.e. `Profile.x86SSE`), written to bits 31:0 of XMM d; bits 127:32 of
XMM d are kept, and the new XMM d is put through the alias lens `xmmLow`, which keeps bits
511:128 of ZMM d. An unmasked exception is `#XM` with the MXCSR the
handler observes (`Float.signal`). -/
def addssStep (d s : XReg) (l : Regs (.addss d s)) : Except Fault (Regs (.addss d s)) :=
  let m : MXCSR := l ⟨.mxcsr, by simp [footprint]⟩
  let zd : BitVec 512 := l ⟨.zmm d.toV, by simp [footprint]⟩
  let xd : BitVec 128 := xmmLow.get zd
  let x := lane .single xd
  let y := lane .single ((l ⟨.zmm s.toV, by simp [footprint]⟩ : BitVec 512).extractLsb' 0 128)
  let r := Silmaril.X86.Float.Scalar.binary m .single .add x y
  match signal m (Silmaril.X86.Float.Scalar.binaryDetected m .single .add x y) with
  | .error m' => .error (.simdException m')
  | .ok m' =>
    .ok (Function.update (Function.update l ⟨.zmm d.toV, by simp [footprint]⟩
      (xmmLow.put zd (setLane .single xd r.value)))
      ⟨.mxcsr, by simp [footprint]⟩ m')

/-- `VPXOR d, a, b` (VEX.256): `YMM d ← YMM a XOR YMM b`, with bits 511:256 of ZMM d zeroed. -/
def vpxor256Step (d a b : BitVec 4) (l : Regs (.vpxor256 d a b)) :
    Except Fault (Regs (.vpxor256 d a b)) :=
  let ya : BitVec 256 :=
    (l ⟨.zmm (vreg a), by simp [footprint]⟩ : BitVec 512).extractLsb' 0 256
  let yb : BitVec 256 :=
    (l ⟨.zmm (vreg b), by simp [footprint]⟩ : BitVec 512).extractLsb' 0 256
  .ok (Function.update l ⟨.zmm (vreg d), by simp [footprint]⟩ ((ya ^^^ yb).setWidth 512))

/-- Unmasked `VPXORD d, a, b` (EVEX.512): `ZMM d ← ZMM a XOR ZMM b`. -/
def vpxordZStep (d a b : VReg) (l : Regs (.vpxordZ d a b)) :
    Except Fault (Regs (.vpxordZ d a b)) :=
  .ok (Function.update l ⟨.zmm d, by simp [footprint]⟩
    ((l ⟨.zmm a, by simp [footprint]⟩ : BitVec 512) ^^^ l ⟨.zmm b, by simp [footprint]⟩))

/-- The pre-computation test of `Fpu.dispose`: an unmasked invalid, denormal-operand or
divide-by-zero condition holds the instruction. -/
def preHolds (x : X87) (e : Exc) : Bool :=
  (e.ie && !masked x 0) || (e.de && !masked x 1) || (e.ze && !masked x 2)

/-- `FCHS` on the x87 state, as `Fpu.exec`: `#MF` if an unmasked exception is pending; stack
underflow if ST(0) is empty (IE and SF; masked, ST(0) becomes the real indefinite; unmasked,
only the status word changes); otherwise the sign bit of ST(0) flips and C1 is cleared. -/
def fchsX87 (x : X87) : Except Fault X87 :=
  if pendingMF x then .error (.x87Exception x.status) else
  let o : Out :=
    if empty x 0 then underflowOut else ⟨x.st 0 ^^^ (1#80 <<< 79), {}, false, false⟩
  let e := effective x o.exc o.tiny
  if preHolds x e then .ok (holdStatus x e)
  else .ok (setC1 (raise (writeSt x 0 o.value) e) o.c1)

/-- `FCHS` on its footprint. -/
def fchsStep (l : Regs .fchs) : Except Fault (Regs .fchs) :=
  (fun x => Function.update l ⟨.x87, rfl⟩ x) <$> fchsX87 (l ⟨.x87, rfl⟩)

end Steps

/-- The step of each instruction on its footprint. -/
def step : (i : InstId) → Regs i → Except Fault (Regs i)
  | .add d s => addStep d s
  | .addss d s => addssStep d s
  | .vpxor256 d a b => vpxor256Step d a b
  | .vpxordZ d a b => vpxordZStep d a b
  | .fchs => fchsStep

/-- The five instructions as an architecture fragment on `Features.State`. -/
abbrev arch : Arch (Except Fault) where
  schema := schema
  State := State
  fields := fields
  Inst := InstId
  footprint := footprint
  step := step

/-- Retire a register-only outcome as the extension machine does: RIP advances by the
instruction length and memory is unchanged; a fault has no effect. -/
def retire (length : Nat) (memory : Memory) : Except Fault State → Result
  | .ok t => .retired (t.advance length) memory
  | .error f => .fault f

end Silmaril.Machine.ArchFragment.X86

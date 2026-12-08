module

public import Silmaril.Machine.ArchFragment.X86.Thms
public import Silmaril.Machine.ArchFragment.RiscV.Thms

/-!
# Examples: x86-64 and RV64I instructions on typed footprints

Concrete runs of every instruction of `ArchFragment/X86` and `ArchFragment/RiscV`, checked by
the kernel (`decide +kernel` or `rfl`, no compiled evaluation): the written values, registers left
untouched, x0, the overlap of XMM, YMM and ZMM in one ZMM cell (and its `RegisterLayout.view`
aliases), the x87 stack, faults, instruction families, common carriers as joins of
`RegisterLayout.Footprint`s, an instruction promoted (`LayoutFrag.promote`) along a
`Rename.ofNames` checked by `decide`, and the same with a next address (`LayoutCFrag.promote`
with the identity address map). The axioms of the main results are pinned at the end.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.Examples

open RegisterFragment RegisterLayout

/-! ## RV64I -/

namespace RV

open Silmaril.Machine.ArchFragment.RiscV

/-- x1 = 10, x2 = 20, x3 = 30, …, x6 = 0x7FFFFFFF, x7 = 1; PC 0x1000. -/
def s0 : Silmaril.RiscV.State :=
  ⟨fun r => if r = 6 then 0x7FFFFFFF else if r = 7 then 1 else BitVec.ofNat 64 (r.toNat * 10),
    0x1000⟩

/-- `ADD x3, x1, x2`. -/
example : (arch.sem (.add 3 1 2) s0).read 3 = 30 := by decide +kernel
/-- Every other register, and the PC, is untouched. -/
example : ∀ r, r ≠ 3 → (arch.sem (.add 3 1 2) s0).read r = s0.read r := by decide +kernel
example : (arch.sem (.add 3 1 2) s0).pc = 0x1000 := rfl
/-- `ADDI x5, x1, -3`. -/
example : (arch.sem (.addi 5 1 (-3)) s0).read 5 = 7 := by decide +kernel
/-- `ADDW x8, x6, x7`: the 32-bit sum `0x80000000`, sign-extended. -/
example : (arch.sem (.addw 8 6 7) s0).read 8 = 0xFFFFFFFF80000000 := by decide +kernel

/-! ### x0 -/

/-- `ADD x0, x1, x2` has footprint `{x1, x2}` and changes nothing. -/
example : (InstId.add 0 1 2).footprint 0 = false ∧ (InstId.add 0 1 2).footprint 1 = true ∧
    (InstId.add 0 1 2).footprint 2 = true := by decide
example : ∀ r, (arch.sem (.add 0 1 2) s0).read r = s0.read r := by decide +kernel
/-- `ADD x4, x0, x2` reads x0 as zero. -/
example : (arch.sem (.add 4 0 2) s0).read 4 = 20 := by decide +kernel

/-! ### Families: partial membership and their join -/

/-- The base instructions `ADD`, `ADDI`. -/
def isBase : InstId → Bool
  | .add .. | .addi .. => true
  | .addw .. => false

/-- `ADDW` is an unsupported opcode of the base family. -/
example : arch.familyMap isBase (.addw 1 2 3) = none := rfl
/-- The base family and the word family join to the family of all three instructions. -/
example : IsLUB {arch.familyMap isBase, arch.familyMap (fun i => !isBase i)}
    (arch.familyMap fun i => isBase i || !isBase i) :=
  arch.isLUB_familyMap _ _

/-! ### A common carrier -/

/-- `ADD x3, x1, x2` then `ADDI x4, x3, 5`. -/
def pairS (i : InstId) : Prop := i = .add 3 1 2 ∨ i = .addi 4 3 5

/-- The join of their footprints in the schema: `{x1, x2, x3, x4}`. -/
def pairG : Footprint schema.layout := arch.fp (.add 3 1 2) ⊔ arch.fp (.addi 4 3 5)

theorem pair_le : ∀ i, pairS i → arch.fp i ≤ pairG := by
  rintro i (rfl | rfl)
  exacts [le_sup_left, le_sup_right]

example : ∀ r : Reg schema.layout, r ∈ pairG ↔ r.1 ∈ [1, 2, 3, 4] := by decide +kernel

/-- Both instructions on the merged storage, and its framing into the whole state. -/
def pairCarrier : arch.onCarrier pairS pairG pair_le ⟶ arch.restrict pairS :=
  arch.carrierHom pairS pairG pair_le

/-- On the carrier: run `ADD`, then `ADDI`; x4 = (10 + 20) + 5. -/
example : (arch.onCarrier pairS pairG pair_le).sem ⟨.addi 4 3 5, Or.inr rfl⟩
    ((arch.onCarrier pairS pairG pair_le).sem ⟨.add 3 1 2, Or.inl rfl⟩
      ((Footprint.frame schema.V pairG).get (arch.regs.get s0))) ⟨schema.reg 4, by decide +kernel⟩ =
    35 := by
  decide +kernel

/-! ### Promotion along a renaming -/

/-- `ADD x3, x1, x2` on its own layout `{x1, x2, x3}`. -/
example : (arch.single (.add 3 1 2)).layout.keys = {1, 2, 3} := by decide +kernel

/-- Its renaming into the schema (`Schema.incl`) is the identity on names, and promoting along it
is the instruction on the schema. -/
example : (arch.single (.add 3 1 2)).promote (schema.incl _) = arch.point (.add 3 1 2) :=
  arch.promote_single _

/-- Another register allocation: x1 ↦ x4, x2 ↦ x5, x3 ↦ x8, checked by `decide`. -/
def alloc : Rename (arch.single (.add 3 1 2)).layout schema.layout :=
  Rename.ofNames (fun r => if r = 1 then 4 else if r = 2 then 5 else if r = 3 then 8 else r)
    (by decide +kernel) (by decide +kernel)

/-- Promoted along `alloc`, the instruction is `ADD x8, x4, x5` on the schema. -/
example : schema.keys.all (fun r =>
    (((arch.single (.add 3 1 2)).promote alloc).sem () (arch.regs.get s0) (schema.reg r) :
      Silmaril.RiscV.Word) ==
    arch.toLayoutFrag.sem (.add 8 4 5) (arch.regs.get s0) (schema.reg r)) = true := by
  decide +kernel

/-- The promotion as an arrow of layout fragments, and of register fragments. -/
example : arch.single (.add 3 1 2) ⟶ (arch.single (.add 3 1 2)).promote alloc :=
  LayoutFrag.promoteHom _ alloc
example : Frag Id := LayoutFrag.toFrag.obj ((arch.single (.add 3 1 2)).promote alloc)

/-- With a next address: `ADD x3, x1, x2` at `a` falls through to `a + 4`. -/
def addAt (a : Silmaril.RiscV.Word) : LayoutCFrag Silmaril.RiscV.Reg Id schema.V :=
  ⟨(arch.single (.add 3 1 2)).layout, PUnit, Silmaril.RiscV.Word,
    fun _ x => ((arch.single (.add 3 1 2)).sem () x, a + 4)⟩

/-- Promoted into the schema with the identity address map: x3 = 30 and the next address. -/
example : @Eq (Silmaril.RiscV.Word × Silmaril.RiscV.Word)
    ((fun o => (o.1 (schema.reg 3), o.2))
      (((addAt 0x1000).promote (schema.incl _) id).sem () (arch.regs.get s0)))
    (30, 0x1004) := by
  decide +kernel

end RV

/-! ## x86-64 -/

namespace X86

open Silmaril.Machine.ArchFragment.X86
open Silmaril.X86.Features (State X87 Fault)

/-- The successor of an outcome, if any (`Except` has no kernel-reducible decidable equality). -/
def ok? {α : Type} : Except Fault α → Option α := Except.toOption

/-- The fault of an outcome, if any. -/
def fault? {α : Type} : Except Fault α → Option Fault
  | .error f => some f
  | .ok _ => none

/-- RAX = 2, RBX = 3, the other general-purpose registers 7; RIP 0x401000; all flags undefined. -/
def core0 : Silmaril.X86.State :=
  { regs := fun r => if r = .rax then 2 else if r = .rbx then 3 else 7, rip := 0x401000,
    flags := ⟨none, none, none, none, none, none⟩ }

/-- TOP = 3; R3 = +1.0 (tag valid), every other register empty; all exceptions masked. -/
def x87ok : X87 :=
  ⟨fun p => if p = 3 then 0x3FFF8000000000000000 else 0, 0x1800, 0x037F, 0xFF3F⟩

/-- ZMM0 all ones; ZMM1 = 1.5f in bits 31:0 and a marker in bits 207:200; ZMM2 = 2.25f;
ZMMi = i + 1 otherwise; opmasks and MXCSR at reset. -/
def s0 : State :=
  { State.ofCore core0 with
    zmm := fun i =>
      if i = 0 then BitVec.allOnes 512
      else if i = 1 then (0xAB#512 <<< 200) ||| 0x3FC00000
      else if i = 2 then 0x40100000
      else BitVec.ofNat 512 (i.val + 1)
    x87 := x87ok }

/-! ### ADD -/

example : (fun t => t.core.read .rax) <$> arch.sem (.add .rax .rbx) s0 = .ok 5 := rfl
example : (fun t => (t.core.flags.zero, t.core.flags.carry)) <$> arch.sem (.add .rax .rbx) s0 =
    .ok (some false, some false) := rfl
/-- Untouched: the other registers, RIP, the vector state. -/
example : ok? ((fun t => (t.core.read .rcx, t.core.rip, t.zmm 5)) <$>
    arch.sem (.add .rax .rbx) s0) =
    some (7, 0x401000, 6) := by decide +kernel

/-! ### ADDSS: legacy SSE keeps bits 511:128 -/

/-- 1.5f + 2.25f = 3.75f in bits 31:0 of XMM1. -/
example : ok? ((fun t => (t.zmm 1).extractLsb' 0 32) <$> arch.sem (.addss .xmm1 .xmm2) s0) =
    some 0x40700000 := by decide +kernel
/-- The marker in bits 207:200 of ZMM1 survives, and MXCSR stays at reset (the sum is exact). -/
example : ok? ((fun t => ((t.zmm 1).extractLsb' 200 8, t.mxcsr.bits)) <$>
    arch.sem (.addss .xmm1 .xmm2) s0) =
    some (0xAB, 0x1F80) := by decide +kernel

/-! ### VPXOR (VEX.256): one ZMM key, bits 511:256 zeroed -/

/-- ZMM0 was all ones; afterwards bits 255:0 hold YMM1 XOR YMM2 and bits 511:256 are zero. -/
example : ok? ((fun t => ((t.zmm 0).extractLsb' 0 32, (t.zmm 0).extractLsb' 200 8,
    (t.zmm 0).extractLsb' 256 256)) <$> arch.sem (.vpxor256 0 1 2) s0) =
    some (0x3FC00000 ^^^ 0x40100000, 0xAB, 0) := by decide +kernel
/-- Hence the XMM0 view changed as well: views of one key are not independent storage. -/
example : (fun t => t.xmm 0 = s0.xmm 0) <$> arch.sem (.vpxor256 0 1 2) s0 = .ok False := by
  rw [vpxor256_sem]
  exact congrArg Except.ok (eq_false (by decide +kernel))

/-- The aliases XMM0 and YMM0 are views of the one schema cell `zmm 0`; VEX.256 changes both. -/
example : ok? ((fun x => ((xmmAlias 0).get x).extractLsb' 0 32) <$>
    arch.toLayoutFrag.sem (.vpxor256 0 1 2) (arch.regs.get s0)) =
    some (0x3FC00000 ^^^ 0x40100000) := by decide +kernel
example : (ymmAlias 1).get (arch.regs.get s0) = s0.ymm 1 := ymmAlias_regs s0 1
/-- A write through the XMM1 alias keeps every other cell. -/
example (x : RegisterSubset schema.V schema.layout) (v : BitVec 128) :
    (xmmAlias 1).put x v (schema.reg (.zmm 2)) = x (schema.reg (.zmm 2)) :=
  view_put_of_ne _ (by decide) x v

/-! ### VPXORD (EVEX.512, unmasked): ZMM16–31 and full width -/

example : ok? ((fun t => t.zmm 16) <$> arch.sem (.vpxordZ 16 17 18) s0) =
    some (18 ^^^ 19) := by
  decide +kernel
example : ok? ((fun t => (t.zmm 17, t.k 1)) <$> arch.sem (.vpxordZ 16 17 18) s0) =
    some (18, 0) := by
  decide +kernel

/-! ### FCHS: TOP-relative physical slots, tags, faults -/

/-- ST(0) is R3; its sign flips; TOP, the tag word and the other registers are unchanged. -/
example : ok? ((fun t => (t.x87.regs 3, t.x87.top, t.x87.tag, t.x87.regs 4)) <$>
    arch.sem .fchs s0) =
    some (0xBFFF8000000000000000, 3, 0xFF3F, 0) := by decide +kernel

/-- With R3 empty (tag word all ones) ST(0) underflows. Masked: ST(0) becomes the real indefinite,
tagged special, and IE and SF are set. -/
example : ok? ((fun t => (t.x87.regs 3, t.x87.tag, t.x87.status)) <$>
    arch.sem .fchs { s0 with x87 := { x87ok with tag := 0xFFFF } }) =
    some (0xFFFFC000000000000000, 0xFFBF, 0x1841) := by decide +kernel

/-- Unmasked IE (control 037EH): the instruction is held; only the status word changes (IE, SF,
ES, B), and R3 keeps its contents. -/
example : ok? ((fun t => (t.x87.regs 3, t.x87.status)) <$>
    arch.sem .fchs { s0 with x87 := { x87ok with tag := 0xFFFF, control := 0x037E } }) =
    some (0x3FFF8000000000000000, 0x98C1) := by decide +kernel

/-- A pending unmasked exception (ES set) is `#MF`, a fault, not undefined behaviour. -/
example : fault? (arch.sem .fchs { s0 with x87 := { x87ok with status := 0x1880 } }) =
    some (Fault.x87Exception 0x1880) := by decide +kernel

/-! ### Families and a common carrier -/

/-- The vector instructions. -/
def isVector : InstId → Bool
  | .addss .. | .vpxor256 .. | .vpxordZ .. => true
  | _ => false

/-- `ADD` is an unsupported opcode of the vector family. -/
example : arch.familyMap isVector (.add .rax .rbx) = none := rfl
example : PMap.Compatible (arch.familyMap isVector)
    (arch.familyMap fun i => !isVector i) :=
  arch.familyMap_compatible _ _

/-- `VPXOR ymm0, ymm1, ymm2` and `VPXORD zmm16, zmm17, zmm18`. -/
def vecS (i : InstId) : Prop := i = .vpxor256 0 1 2 ∨ i = .vpxordZ 16 17 18

/-- The join of their footprints: six ZMM cells. -/
def vecG : Footprint schema.layout := arch.fp (.vpxor256 0 1 2) ⊔ arch.fp (.vpxordZ 16 17 18)

theorem vec_le : ∀ i, vecS i → arch.fp i ≤ vecG := by
  rintro i (rfl | rfl)
  exacts [le_sup_left, le_sup_right]

example : vecG.card = 6 := by decide +kernel

/-- Both instructions on six ZMM keys, framed into `Features.State`. -/
def vecCarrier : arch.onCarrier vecS vecG vec_le ⟶ arch.restrict vecS :=
  arch.carrierHom vecS vecG vec_le

end X86

/-! ## Axioms of the main results -/

/-- info: 'Silmaril.Machine.ArchFragment.Schema.frame_comp_localEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.Schema.frame_comp_localEquiv

/-- info: 'Silmaril.Machine.ArchFragment.Schema.frame_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.Schema.frame_incl

/-- info: 'Silmaril.Machine.ArchFragment.Arch.sem_eq_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.Arch.sem_eq_subset

/-- info: 'Silmaril.Machine.ArchFragment.Arch.promote_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.Arch.promote_single

/-- info: 'Silmaril.Machine.ArchFragment.Arch.sem_eq_widen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.Arch.sem_eq_widen

/-- info: 'Silmaril.Machine.ArchFragment.Arch.isLUB_familyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.Arch.isLUB_familyMap

/-- info: 'Silmaril.Machine.ArchFragment.Arch.sem_get_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.Arch.sem_get_of_not_mem

/-- info: 'Silmaril.Machine.ArchFragment.RiscV.sem_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.RiscV.sem_eq

/-- info: 'Silmaril.Machine.ArchFragment.X86.add_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.X86.add_sem

/-- info: 'Silmaril.Machine.ArchFragment.X86.addss_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.X86.addss_exec

/-- info: 'Silmaril.Machine.ArchFragment.X86.addss_value_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.X86.addss_value_std

/-- info: 'Silmaril.Machine.ArchFragment.X86.vpxor256_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.X86.vpxor256_exec

/-- info: 'Silmaril.Machine.ArchFragment.X86.vpxordZ_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.X86.vpxordZ_sem

/-- info: 'Silmaril.Machine.ArchFragment.X86.vpxordZ_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.X86.vpxordZ_lane

/-- info: 'Silmaril.Machine.ArchFragment.X86.fchs_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.X86.fchs_exec

/-- info: 'Silmaril.Machine.ArchFragment.X86.fchsX87_regs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Machine.ArchFragment.X86.fchsX87_regs

end Silmaril.Machine.ArchFragment.Examples

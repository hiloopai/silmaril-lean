module

import Silmaril.Machine.ArchFragment.X86.Fchs.Extended80.Thms

/-! # FCHS at the end of an executable region -/

namespace Silmaril.Machine.ArchFragment.X86.Fchs

open Silmaril.Process (Memory)
open Silmaril.X86.Features
open Silmaril.X86.Features.FeatureSet (baseline64)

private def code : Memory :=
  ⟨[⟨0x1000, 2, ⟨true, false, true⟩⟩], Memory.install ∅ 0x1000 [0xD9, 0xE0]⟩

private def initial (x : X87) : MState :=
  let core : Silmaril.X86.State :=
    { regs := fun _ => 0, rip := 0x1000, flags := ⟨none, none, none, none, none, none⟩ }
  ⟨(State.ofCore core).setX87 x, code⟩

private theorem fetched (x : X87) :
    (initial x).memory.fetchBytes (initial x).state.core.rip.toNat 2 = some [0xD9, 0xE0] :=
  Memory.readWith_eq code .execute 0x1000 [0xD9, 0xE0] (by decide) (Memory.install_get _ _ _)

private def retired? : Outcome → Option (BitVec 64 × BitVec 80 × BitVec 16 × BitVec 16)
  | .retired m => some (m.state.rip, m.state.x87.st 0, m.state.x87.status, m.state.x87.tag)
  | _ => none

-- TOP = 3, C1 set, signaling NaN with payload 7 in R3. FCHS does not quiet it.
private def snan : X87 :=
  ⟨fun p => if p = 3 then 0x7FFF8000000000000007 else 0, 0x1A00, 0x037F, 0xFFBF⟩

example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0 (initial snan)) =
    some (0x1002, 0xFFFF8000000000000007, 0x1800, 0xFFBF) := by
  rw [step_eq Fpu.pairwiseDisjoint (by simp) (fetched _), fchs_sem]
  decide +kernel

example : decode80 0xFFFF8000000000000007 = .nan true := by decide +kernel

-- An occupied slot with a stale valid tag. Writing -0 retags it as zero.
private def zero : X87 := { snan with regs := fun _ => 0, tag := 0xFF3F }

example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0 (initial zero)) =
    some (0x1002, 0x80000000000000000000, 0x1800, 0xFF7F) := by
  rw [(step_neg (F := baseline64) (exit := 0) Fpu.pairwiseDisjoint (by simp)
    (fetched zero) (by decide) (by decide) (by decide)).1]
  decide +kernel

-- Empty ST(0), masked invalid. Deliver the indefinite and retag R3 as special.
example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial { snan with tag := 0xFFFF })) =
    some (0x1002, 0xFFFFC000000000000000, 0x1841, 0xFFBF) := by
  rw [step_eq Fpu.pairwiseDisjoint (by simp) (fetched _), fchs_sem]
  decide +kernel

-- Unmasked invalid. Retire with ES set and R3 still empty.
example : retired? (Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial { snan with tag := 0xFFFF, control := 0x037E })) =
    some (0x1002, 0x7FFF8000000000000007, 0x98C1, 0xFFFF) := by
  rw [step_eq Fpu.pairwiseDisjoint (by simp) (fetched _), fchs_sem]
  decide +kernel

example : Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0
    (initial { snan with status := 0x98C1 }) = .fault (.x87Exception 0x98C1) := by
  rw [step_eq Fpu.pairwiseDisjoint (by simp) (fetched _), fchs_sem]
  rfl

-- The feature check takes precedence even with ES set.
example : Silmaril.X86.Features.step (FeatureSet.ofList []) [floatExt, Fpu.ext] 0
    (initial { snan with status := 0x98C1 }) = .featureUD .x87 := by
  rw [step_eq Fpu.pairwiseDisjoint (by simp) (fetched _)]
  rfl

/-! ## Both stored words and the encoding class after retirement -/

open Silmaril.Numeric.Ieee754 (X87Extended80)
open Silmaril.Numeric.Ieee754.Std (X87Class)

private def typedInput (a : X87Extended80) : X87 := { snan with regs := fun _ => a.toBits }

private def typedRun (a : X87Extended80) : Option (X87Extended80 × X87Class) :=
  match Silmaril.X86.Features.step baseline64 [floatExt, Fpu.ext] 0 (initial (typedInput a)) with
  | .retired m =>
    let b := X87Extended80.ofBits (m.state.x87.st 0)
    some (b, b.classify)
  | _ => none

private theorem typedRun_eq (a : X87Extended80) :
    typedRun a = some ({ a with signExp := a.signExp ^^^ 0x8000 }, a.classify) := by
  obtain ⟨y, hr, _, hb, hc, _⟩ := step_extended80 (F := baseline64) (exit := 0)
    Fpu.pairwiseDisjoint (by simp) (fetched (typedInput a)) (by decide)
    (show Fpu.X87Ops.pendingMF snan = false by decide) (show Fpu.X87Ops.empty snan 0 = false by decide)
  unfold typedRun
  rw [hr]
  change some (X87Extended80.ofBits (y.st 0), (X87Extended80.ofBits (y.st 0)).classify) = _
  rw [hc, hb, show (initial (typedInput a)).state.x87.st 0 = a.toBits from rfl,
    X87Extended80.ofBits_toBits]

example : typedRun (.zero true) = some (.zero false, .zero) := by
  rw [typedRun_eq]; decide +kernel

example : typedRun ⟨0x7FFF, 0x8000000000000007⟩ =
    some (⟨0xFFFF, 0x8000000000000007⟩, .signalingNaN) := by
  rw [typedRun_eq]; decide +kernel

-- No normalization of an exponent-zero encoding with J set.
example : typedRun ⟨0, 0x8000000000000000⟩ =
    some (⟨0x8000, 0x8000000000000000⟩, .pseudoDenormal) := by
  rw [typedRun_eq]; decide +kernel

-- With J clear this unsupported image remains distinct from a signaling NaN.
example : typedRun ⟨0x7FFF, 7⟩ = some (⟨0xFFFF, 7⟩, .pseudoNaN) := by
  rw [typedRun_eq]; decide +kernel

/-! ## Axiom checks -/

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fchs.fields_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fields_flip

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fchs.decode_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_flip

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fchs.step_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_eq

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fchs.step_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_neg

/-- info: 'Silmaril.Machine.ArchFragment.X86.Fchs.step_extended80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms step_extended80

end Silmaril.Machine.ArchFragment.X86.Fchs

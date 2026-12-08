module

public import Silmaril.Machine.ArchFragment.X86.Defs

/-!
# Proofs: the x86 architecture fragment agrees with the existing x86 models

Restated in `Silmaril/Machine/ArchFragment/X86/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86

open Silmaril.Machine Silmaril.Machine.ArchFragment Silmaril.Machine.ArchFragment.X86
open Silmaril.X86 (Reg Word Flags XReg AluOp)
open Silmaril.X86.Features (State VReg X87 Fault Result)
open Silmaril.X86.Float (MXCSR)
open Silmaril.X86.Features (floatExt floatResult)
open Silmaril.X86.Features.Avx (vreg)
open Silmaril.X86.Float (lane setLane signal)
open Silmaril.Process (Memory)

/-! ## Writing one key -/

theorem writeKey_gpr (s : State) (r : Reg) (v : Word) :
    writeKey fields s (.gpr r) v = { s with core := s.core.write r v } := by
  unfold writeKey fields Silmaril.X86.State.write
  dsimp only
  congr 2
  funext q
  by_cases h : q = r
  · subst h; simp
  · simp [h]

theorem writeKey_flags (s : State) (f : Flags) :
    writeKey fields s .flags f = { s with core := { s.core with flags := f } } := rfl

theorem writeKey_zmm (s : State) (i : VReg) (v : BitVec 512) :
    writeKey fields s (.zmm i) v = s.writeZmm i v := by
  unfold writeKey fields State.writeZmm
  dsimp only
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem writeKey_mxcsr (s : State) (m : MXCSR) : writeKey fields s .mxcsr m = s.setMxcsr m := rfl

theorem writeKey_x87 (s : State) (x : X87) : writeKey fields s .x87 x = s.setX87 x := rfl

/-- The typed-key frame of a footprint (`Arch.sem_eq_subset`). -/
abbrev keyFrame (F : Key → Bool) :=
  fields.comp (RegisterFrame.subset schema.Val fun k => F k = true)

theorem put_update (F : Key → Bool) (s : State) (l : schema.Storage F) {k : Key}
    (h : F k = true) (v : Val k) :
    (keyFrame F).put s (Function.update l ⟨k, h⟩ v) = writeKey fields ((keyFrame F).put s l) k v :=
  comp_subset_put_update fields F s l h v

theorem sem_apply (i : InstId) (s : State) :
    arch.sem i s = (keyFrame (footprint i)).put s <$> step i ((keyFrame (footprint i)).get s) :=
  Arch.sem_apply arch i s

/-! ## The steps on the whole state -/

theorem add_sem (d r : Reg) (s : State) :
    arch.sem (.add d r) s =
      .ok { s with core := (Silmaril.X86.Instr.alu .add d r).exec s.core } := by
  rw [sem_apply]
  show (keyFrame (footprint (.add d r))).put s <$> addStep d r ((keyFrame _).get s) = _
  simp only [addStep]
  show Except.ok _ = _
  erw [put_update, put_update, RegisterFrame.put_get, writeKey_gpr]
  rfl

theorem vpxordZ_sem (d a b : VReg) (s : State) :
    arch.sem (.vpxordZ d a b) s = .ok (s.writeZmm d (s.zmm a ^^^ s.zmm b)) := by
  rw [sem_apply]
  show (keyFrame (footprint (.vpxordZ d a b))).put s <$>
    vpxordZStep d a b ((keyFrame _).get s) = _
  simp only [vpxordZStep]
  show Except.ok _ = _
  erw [put_update, RegisterFrame.put_get, writeKey_zmm]
  rfl

theorem vpxor256_sem (d a b : BitVec 4) (s : State) :
    arch.sem (.vpxor256 d a b) s =
      .ok (s.writeYmmVex (vreg d) (s.ymm (vreg a) ^^^ s.ymm (vreg b))) := by
  rw [sem_apply]
  show (keyFrame (footprint (.vpxor256 d a b))).put s <$>
    vpxor256Step d a b ((keyFrame _).get s) = _
  simp only [vpxor256Step]
  show Except.ok _ = _
  erw [put_update, RegisterFrame.put_get, writeKey_zmm]
  rfl

theorem vpxor256_exec (i : Silmaril.X86.Features.Avx.Syntax) (hop : i.1.op = .pxor)
    (hl : i.1.l = true) {b : BitVec 4}
    (hrm : i.1.rm = .reg b) (len : Nat) (s : State) (mem : Memory) :
    Silmaril.X86.Features.Avx.exec i len s mem =
      retire len mem (arch.sem (.vpxor256 i.1.reg i.1.vvvv b) s) := by
  rw [vpxor256_sem]
  unfold Silmaril.X86.Features.Avx.exec
  simp only [hop, hrm, Silmaril.X86.Features.Avx.intOp?, Silmaril.X86.Features.Avx.readSrc,
    Silmaril.X86.Features.Avx.retireV, Except.map, Silmaril.X86.Features.Avx.writeV, hl]
  rfl

theorem fchs_sem (s : State) : arch.sem .fchs s = (fun x => s.setX87 x) <$> fchsX87 s.x87 := by
  rw [sem_apply]
  show (keyFrame (footprint .fchs)).put s <$> fchsStep ((keyFrame _).get s) = _
  simp only [fchsStep]
  erw [← comp_map]
  refine congrArg (fun f => f <$> fchsX87 s.x87) (funext fun x => ?_)
  erw [Function.comp_apply, put_update, RegisterFrame.put_get]
  rfl

open Silmaril.X86.Features.Fpu Silmaril.X86.Features.Fpu.X87Ops in
theorem fchs_exec (len : Nat) (s : State) (mem : Memory) :
    Silmaril.X86.Features.Fpu.exec (.nullary .fchs) len s mem =
      retire len mem (arch.sem .fchs s) := by
  rw [fchs_sem]
  unfold Silmaril.X86.Features.Fpu.exec fchsX87
  by_cases hp : pendingMF s.x87
  · simp [hp, Instr.waits]
    rfl
  · simp only [hp, Instr.waits, execBody, unaryOp, finishReg, dispose, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte]
    by_cases he : empty s.x87 0 = true <;> by_cases hm4 : masked s.x87 4 = true <;>
      by_cases hm0 : masked s.x87 0 = true <;>
      simp [he, hm4, hm0, effective, underflowOut, preHolds, retire, retireX, Functor.map,
        Except.map]

open Silmaril.X86.Features.Fpu Silmaril.X86.Features.Fpu.X87Ops in
theorem fchsX87_regs {x y : X87} (h : fchsX87 x = .ok y) {p : Fin 8} (hp : p ≠ x.phys 0) :
    y.regs p = x.regs p := by
  unfold fchsX87 at h
  simp only at h
  split_ifs at h <;> cases h <;> simp [holdStatus, holdFlags, setC1, setC, setStatus, raise,
      writeSt, setPhysTag, hp]

theorem toV_ofBitVec (j : VReg) (h : j.val < 16) :
    (XReg.ofBitVec (BitVec.ofNat 4 j.val)).toV = j := by
  apply Fin.ext
  simp only [XReg.toV, XReg.toBitVec_ofBitVec, BitVec.toNat_ofNat]
  omega

theorem withFloat_writeX (s : State) (i : Silmaril.X86.Float.Instr) (d : XReg) (v : BitVec 128)
    (m : MXCSR) :
    s.withFloat (Silmaril.X86.Float.advance i { s.toFloat.writeX d v with mxcsr := m }) =
      ((s.writeXmmLegacy d.toV v).setMxcsr m).advance (Silmaril.X86.Float.encode i).length := by
  obtain ⟨core, zmm, k, mxcsr, x87⟩ := s
  unfold State.withFloat
  simp only [Silmaril.X86.Float.advance, State.toFloat, Silmaril.X86.Float.State.writeX,
    State.writeXmmLegacy, State.writeZmm, State.setMxcsr, State.advance, State.setRip, State.rip]
  congr 1
  funext j
  simp only [RegisterFile.write]
  by_cases hj : j.val < 16
  · simp only [hj, ↓reduceIte]
    by_cases hd : XReg.ofBitVec (BitVec.ofNat 4 j.val) = d
    · have : j = d.toV := by rw [← hd, toV_ofBitVec j hj]
      subst this
      simp only [hd, ↓reduceIte]
    · have : j ≠ d.toV := fun e => hd (by rw [e]; simp [XReg.toV])
      simp only [hd, ↓reduceIte, this, toV_ofBitVec j hj, State.upper128, State.xmm]
      exact Silmaril.X86.Features.extractLsb'_append_extractLsb' (n := 384) (m := 128) _
  · have : j ≠ d.toV := fun e => hj (e ▸ XReg.toV_lt d)
    simp only [hj, this, ↓reduceIte]

theorem addss_sem (d r : XReg) (s : State) :
    arch.sem (.addss d r) s =
      let x := lane .single (s.xmm d.toV)
      let y := lane .single (s.xmm r.toV)
      match signal s.mxcsr
          (Silmaril.X86.Float.Scalar.binaryDetected s.mxcsr .single .add x y) with
      | .error m => .error (.simdException m)
      | .ok m => .ok ((s.writeXmmLegacy d.toV (setLane .single (s.xmm d.toV)
          (Silmaril.X86.Float.Scalar.binary s.mxcsr .single .add x y).value)).setMxcsr m) := by
  rw [sem_apply]
  show (keyFrame (footprint (.addss d r))).put s <$> addssStep d r ((keyFrame _).get s) = _
  simp only [addssStep]
  cases hsig : signal s.mxcsr (Silmaril.X86.Float.Scalar.binaryDetected s.mxcsr .single
      .add (lane .single (s.xmm d.toV)) (lane .single (s.xmm r.toV))) with
  | error m =>
    split
    next m' heq => cases hsig.symm.trans heq; rfl
    next m' heq => cases hsig.symm.trans heq
  | ok m =>
    split
    next m' heq => cases hsig.symm.trans heq
    next m' heq =>
      cases hsig.symm.trans heq
      show Except.ok _ = _
      erw [put_update, put_update, RegisterFrame.put_get, writeKey_zmm]
      rfl

theorem addss_exec (d r : XReg) (n : Nat) (s : State) (mem : Memory) :
    floatExt.exec (.arith .add .single d (.reg r)) n s mem =
      retire (Silmaril.X86.Float.encode (.arith .add .single d (.reg r))).length mem
        (arch.sem (.addss d r) s) := by
  rw [addss_sem]
  show floatResult s (Silmaril.X86.Float.Instr.exec _ s.toFloat mem) = _
  simp only [Silmaril.X86.Float.Instr.exec, Silmaril.X86.Float.readLane,
    Silmaril.X86.Float.ArithOp.kind, Silmaril.X86.Float.finish]
  cases hsig : signal s.mxcsr (Silmaril.X86.Float.Scalar.binaryDetected s.mxcsr .single
      .add (lane .single (s.xmm d.toV)) (lane .single (s.xmm r.toV))) with
  | error m =>
    split
    next m' heq => cases hsig.symm.trans heq; rfl
    next m' heq => cases hsig.symm.trans heq
  | ok m =>
    split
    next m' heq => cases hsig.symm.trans heq
    next m' heq =>
      cases hsig.symm.trans heq
      show Result.retired _ mem = Result.retired _ mem
      rw [withFloat_writeX]
      rfl

theorem addss_upper128 {d r : XReg} {s t : State} (h : arch.sem (.addss d r) s = .ok t) :
    t.upper128 d.toV = s.upper128 d.toV := by
  rw [addss_sem] at h
  simp only at h
  split at h
  · cases h
  · cases h
    exact State.upper128_writeXmmLegacy_same s _ _

theorem xor_lane (x y : BitVec 512) (j : Nat) :
    Silmaril.X86.Features.Avx.lane 32 j (x ^^^ y) =
      Silmaril.X86.Features.Avx.lane 32 j x ^^^ Silmaril.X86.Features.Avx.lane 32 j y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Silmaril.X86.Features.Avx.lane, hi]

end Silmaril.Proofs.Machine.ArchFragment.X86

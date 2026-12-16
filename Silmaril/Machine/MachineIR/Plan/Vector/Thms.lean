module

public import Silmaril.Machine.MachineIR.Plan.Vector.Defs
public import Silmaril.Machine.MachineIR.Rewrite.Thms
import Silmaril.Proofs.Machine.MachineIR.Plan.Vector.Lanes
import Silmaril.Proofs.Machine.MachineIR.Plan.Vector.Legacy
import Silmaril.Proofs.Machine.MachineIR.Plan.Vector.Wide
import Silmaril.Proofs.Machine.MachineIR.Plan.Vector.Sound

/-! SIMD rewrites for the executable MachineIR dialect. Equalities of results include
the entire machine state on retirement and the specific stop on failure. -/

public section
namespace Silmaril.Machine.MachineIR.Plan.Vector
open MachineIR
open Silmaril.X86 hiding State fetch
open Silmaril.X86.Features hiding State Result

theorem simd_sound (i : Sse9.Instr) (n : Nat) (s : State) :
    (Source.simd i).exec n s = (Summary.mk n (simd i)).eval s :=
  Proofs.Machine.MachineIR.Plan.Vector.simd_sound i n s

theorem sse2_sound {i : Sse2.Instr} {e : Effect} (h : sse2 i = some e) (n : Nat) (s : State) :
    (Source.sse2 i).exec n s = (Summary.mk n e).eval s :=
  Proofs.Machine.MachineIR.Plan.Vector.sse2_sound h n s

theorem packed_sound {i : SsePacked.Instr} {e : Effect} (h : packed i = some e) (n : Nat) (s : State) :
    (Source.packed i).exec n s = (Summary.mk n e).eval s :=
  Proofs.Machine.MachineIR.Plan.Vector.packed_sound h n s

theorem summarize_sound {op : Op} {q : Summary} (h : summarize op = some q) (s : State) :
    op.eval s = q.eval s :=
  Proofs.Machine.MachineIR.Plan.Vector.summarize_sound h s

/-- Produce the summary and its proof without choosing or executing an input state. -/
@[expose] def certify (op : Op) : Option { q : Summary // ∀ s, op.eval s = q.eval s } :=
  match h : summarize op with
  | none => none
  | some q => some ⟨q, summarize_sound h⟩

theorem fromBytes_sound {bytes : List Byte} {q : Summary} (h : fromBytes bytes = some q) :
    ∃ op, validate bytes op = true ∧ ∀ s, op.eval s = q.eval s :=
  Proofs.Machine.MachineIR.Plan.Vector.fromBytes_sound h

/-- An exact slice identifies a typed source instruction with this result on every input. -/
theorem fromBytes_source {bytes : List Byte} {q : Summary} (h : fromBytes bytes = some q) :
    ∃ i, decodeExact bytes = some i ∧ ∀ s, i.exec bytes.length s = q.eval s := by
  obtain ⟨op, valid, he⟩ := fromBytes_sound h
  obtain ⟨i, hd, hi, _⟩ := validate_sound valid
  exact ⟨i, hd, fun s => (hi s).symm.trans (he s)⟩

/-- The premise expected by MachineIR.Rewrite.select_sound for any backend list. -/
theorem backend_sound (op : Op) (f : State → Result) (h : backend op = some f) : f = op.eval := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact funext fun s => (summarize_sound hq s).symm

/-- Includes all refusals and stops, even when a store changes executable memory. -/
theorem step_eq (table : Table) : Rewrite.step [backend] table = checkedStep (lookup table) :=
  Rewrite.step_eq [backend] (by simpa using backend_sound) table

/-- The bounded lambda-SSA export with the SIMD interpreter installed. -/
theorem program_iff (table : Table) (k : Nat) (env : Isotope.LambdaSSA.Semantics.Env SSA.Datum)
    (s : State) (h : env 0 = .atom (.state s)) (v : Isotope.Value SSA.Datum) :
    Isotope.LambdaSSA.Semantics.Tm.Eval SSA.instr env (SSA.program table k) () v () ↔
      v = SSA.result (run (Rewrite.step [backend] table) k s) := by
  rw [step_eq]
  exact SSA.program_iff table k env s h v

/-- A summary never bypasses the current fetch or the row validator. -/
theorem checkedStep_summary {code : Code} {row : Row} {q : Summary} {s : State}
    (entry : code s.cpu.core.rip = some row) (h : summarize row.op = some q) :
    checkedStep code s = (fetch s).bind fun (_, bytes) =>
      if row.bytes ≠ bytes then .error .changed
      else if validate bytes row.op then .ok (q.eval s)
      else .error .invalid :=
  Proofs.Machine.MachineIR.Plan.Vector.checkedStep_summary entry h

/-- Peel one validated instruction. The suffix can contain any MachineIR operation. -/
theorem run_summary {code : Code} {row : Row} {q : Summary} {s : State} {i : Source}
    (entry : code s.cpu.core.rip = some row) (loaded : fetch s = .ok (i, row.bytes))
    (valid : validate row.bytes row.op = true) (h : fromBytes row.bytes = some q) (k : Nat) :
    run (checkedStep code) (k + 1) s =
      match q.eval s with
      | .error fault => .ok (.error fault)
      | .ok t => run (checkedStep code) k t :=
  Proofs.Machine.MachineIR.Plan.Vector.run_summary entry loaded valid h k

theorem retirement_frame {op : Op} {q : Summary} {s t : State}
    (h : summarize op = some q) (retired : op.eval s = .ok t) :
    t.cpu.core.rip = next s q.length ∧ t.cpu.core.flags = s.cpu.core.flags ∧
    t.cpu.core.fsBase = s.cpu.core.fsBase ∧ t.cpu.mxcsr = s.cpu.mxcsr :=
  Proofs.Machine.MachineIR.Plan.Vector.retirement_frame h retired

@[simp] theorem eval_clear (d : XReg) (n : Nat) (s : State) :
    (Summary.mk n (.clear d)).eval s = .ok ((Write.xmm d 0).commit s n) := rfl

theorem eval_vector_read {arg : Input} {s : State} {n : Nat} {v : BitVec 128}
    (h : arg.read s n = .ok v) (d : XReg) (f : Combine) :
    (Summary.mk n (.vector d f arg)).eval s =
      .ok ((Write.xmm d (f.eval (s.cpu.xmm d) v)).commit s n) := by
  simp only [Summary.eval, Effect.compute, h]
  rfl

@[simp] theorem eval_vector_reg (d r : XReg) (f : Combine) (n : Nat) (s : State) :
    (Summary.mk n (.vector d f (.reg r))).eval s =
      .ok ((Write.xmm d (f.eval (s.cpu.xmm d) (s.cpu.xmm r))).commit s n) := rfl

theorem eval_vector_fault {arg : Input} {s : State} {n : Nat} {fault : Stop}
    (h : arg.read s n = .error fault) (d : XReg) (f : Combine) :
    (Summary.mk n (.vector d f arg)).eval s = .error fault := by
  simp only [Summary.eval, Effect.compute, h]
  rfl

@[simp] theorem commit_xmm (d r : XReg) (v : BitVec 128) (s : State) (n : Nat) :
    ((Write.xmm d v).commit s n).cpu.xmm r = if r = d then v else s.cpu.xmm r := rfl

/-! ## Projection rules

These remove both kinds of lane-packing folds without evaluating the inputs.
The bounds prevent reasoning about truncated or absent lanes. -/

theorem sse2_lane (w n i : Nat) (g : Nat → BitVec w) (hi : i < n) (fits : w * (i + 1) ≤ 128) :
    Sse2.lane w i (Sse2.ofLanes w n g) = g i :=
  Proofs.Machine.MachineIR.Plan.Vector.sse2_lane w n i g hi fits

theorem packed_lane (w i : Nat) (f : Nat → Nat) (hi : i < 128 / w) :
    SsePacked.lane w i (SsePacked.ofLanes w f) = BitVec.ofNat w (f i) :=
  Proofs.Machine.MachineIR.Plan.Vector.packed_lane w i f hi

theorem lanewise (w i : Nat) (f : BitVec w → BitVec w → BitVec w)
    (d v : BitVec 128) (hi : i < 128 / w) :
    Sse2.lane w i (Sse2.lanewise w f d v) = f (Sse2.lane w i d) (Sse2.lane w i v) :=
  sse2_lane w _ i _ hi ((Nat.mul_le_mul_left w hi).trans (Nat.mul_div_le 128 w))

theorem add_lane (l : Sse2.Lane) (i : Nat) (d v : BitVec 128) (hi : i < 128 / l.width) :
    Sse2.lane l.width i ((Combine.binary (.add l)).eval d v) =
      Sse2.lane l.width i d + Sse2.lane l.width i v :=
  lanewise _ _ (· + ·) d v hi

theorem shuffle32_lane (imm : Byte) (i : Nat) (d v : BitVec 128) (hi : i < 4) :
    Sse2.lane 32 i ((Combine.shuffle32 imm).eval d v) =
      Sse2.lane 32 (imm.extractLsb' (2 * i) 2).toNat v :=
  sse2_lane 32 4 i _ hi (by omega)

theorem insert_lane (imm : Byte) (i : Nat) (a : BitVec 16) (v : BitVec 128) (hi : i < 8) :
    Sse2.lane 16 i (Sse2.insertWord imm a v) =
      if i = (imm.extractLsb' 0 3).toNat then a else Sse2.lane 16 i v :=
  sse2_lane 16 8 i _ hi (by omega)

theorem pcmpgtd_lane (i : Nat) (d v : BitVec 128) (hi : i < 4) :
    SsePacked.lane 32 i ((Combine.integer .pcmpgtd).eval d v) =
      if (SsePacked.lane 32 i v).slt (SsePacked.lane 32 i d) then BitVec.allOnes 32 else 0 := by
  simp only [Combine.eval, SsePacked.PIntOp.eval, SsePacked.map2, packed_lane 32 i _ hi,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, SsePacked.mask]

theorem pshuflw_lane (imm : Byte) (i : Nat) (v : BitVec 128) (hi : i < 8) :
    SsePacked.lane 16 i (SsePacked.ShufKind.lw.eval imm v) =
      SsePacked.lane 16 (if i < 4 then SsePacked.sel2 imm i else i) v := by
  rw [SsePacked.ShufKind.eval, packed_lane 16 i _ hi]
  split <;> simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem shufpd_lane (imm : Byte) (i : Nat) (d v : BitVec 128) (hi : i < 2) :
    SsePacked.lane 64 i ((Combine.shufflePair .double imm).eval d v) =
      SsePacked.lane 64 ((imm.toNat >>> i) % 2) (if i = 0 then d else v) := by
  simp only [Combine.eval, SsePacked.shufpEval, packed_lane 64 i _ hi,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Silmaril.Machine.MachineIR.Plan.Vector

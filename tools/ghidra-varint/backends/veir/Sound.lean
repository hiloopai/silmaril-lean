module

public import Runner
public import Silmaril.Machine.Ghidra.Varint.Thms
import all Veir.Interpreter.Basic
import all Veir.Data.LLVM.Int.Basic
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

public section

namespace GhidraReplay
open Veir
open Silmaril.Machine.Ghidra.Varint

/-- Completion within any fuel bound implies the same result and entire final
interpreter state in VeIR's unbounded CFG semantics. -/
theorem run_sound {ctx : WfIRContext OpCode} (fuel : Nat) (block : BlockPtr)
    (args : Array RuntimeValue) (s : InterpreterState ctx) (h : block.InBounds ctx.raw)
    (trace out : Trace) (result : InterpreterState ctx × Array RuntimeValue)
    (success : run fuel block args s h trace = .ok (out, some result)) :
    interpretBlockCFG block args s h = .ok result := by
  induction fuel generalizing block args s trace with
  | zero => simp [run] at success
  | succ n ih =>
    rw [interpretBlockCFG]
    rw [run] at success
    cases he : interpretBlock block args s h with
    | fail op => simp [he] at success
    | ub op => simp [he] at success
    | ok p =>
      obtain ⟨s', action⟩ := p
      cases action with
      | «return» res => simp_all
      | branch res next =>
        by_cases hb : next.InBounds ctx.raw
        · simp only [he, dite_eq_left hb] at success ⊢
          exact ih next res s' hb _ success
        · simp [he, hb] at success

/-- Length ABI in block argument order. As in the external runner, the
registers of a well-sized input are represented by their unsigned words. -/
@[expose] def encode (r : Regs) : Array RuntimeValue :=
  let word (w x : Nat) := RuntimeValue.int w (.val (BitVec.ofNat w x))
  #[word 64 r.rdi, word 64 r.rax, word 8 r.cf, word 8 r.of_, word 8 r.sf, word 8 r.pf, word 8 r.zf]

/-- Local proof obligation. A successful raw instruction must have the same
successor (or return), register vector and unchanged memory in the target.
The invariant can restrict the obligation to reachable machine states. -/
@[expose] def BlocksAgree {ctx : WfIRContext OpCode} (program : List Instr) (label : Nat → BlockPtr)
    (inv : Nat → Regs → InterpreterState ctx → Prop) : Prop :=
  ∀ pc r s (h : (label pc).InBounds ctx.raw) i flow,
    inv pc r s → program.find? (·.pc == pc) = some i → i.step r = .ok flow →
    ∃ s' : InterpreterState ctx, s'.memory = s.memory ∧
      match flow with
      | .done r' => interpretBlock (label pc) (encode r) s h = .ok (s', .return (encode r'))
      | .next dest r' =>
        (label dest).InBounds ctx.raw ∧ inv dest r' s' ∧
        interpretBlock (label pc) (encode r) s h = .ok (s', .branch (encode r') (label dest))

/-- Block agreement composes around arbitrary back edges with the same fuel. -/
theorem run_of_blocks {ctx : WfIRContext OpCode} {program label inv}
    (agree : BlocksAgree (ctx := ctx) program label inv) (fuel pc : Nat) (r : Regs)
    (s : InterpreterState ctx) (h : (label pc).InBounds ctx.raw)
    (initial : inv pc r s) (trace : Trace) (final : Regs)
    (success : execute program fuel pc r = .ok final) :
    ∃ out s', run fuel (label pc) (encode r) s h trace = .ok (out, some (s', encode final)) ∧
      s'.memory = s.memory := by
  induction fuel generalizing pc r s trace with
  | zero => simp [execute] at success
  | succ n ih =>
    rw [execute] at success
    cases hf : program.find? (·.pc == pc) with
    | none => simp [hf] at success
    | some i =>
      cases hs : i.step r with
      | error err => simp [hf, hs, bind, Except.bind] at success
      | ok flow =>
        obtain ⟨s', mem, ht⟩ := agree pc r s h i flow initial hf hs
        cases flow with
        | done r' =>
          dsimp only at ht
          simp [hf, hs, bind, Except.bind, pure, Except.pure] at success
          subst r'
          exact ⟨trace.push (label pc, encode final), s', by rw [run, ht], mem⟩
        | next dest r' =>
          simp [hf, hs, bind, Except.bind] at success
          obtain ⟨hi, hinv, ht⟩ := ht
          obtain ⟨out, endState, hr, hm⟩ :=
            ih dest r' s' hi hinv (trace.push (label pc, encode r')) success
          exact ⟨out, endState, by rw [run, ht]; simpa [hi], hm.trans mem⟩

/-- Conditional length theorem about VeIR's actual CFG. The parser, emitter
and per-block obligations for the emitted artifact are outside this theorem. -/
theorem length_of_blocks {ctx : WfIRContext OpCode} {label inv}
    (agree : BlocksAgree (ctx := ctx) code label inv) (r : Regs) (bound : r.rdi < 2^64)
    (s : InterpreterState ctx) (h : (label 0).InBounds ctx.raw) (initial : inv 0 r s) :
    ∃ final s', interpretBlockCFG (label 0) (encode r) s h = .ok (s', encode final) ∧
      s'.memory = s.memory ∧ final.rdi = 0 ∧ final.rax = groups 10 r.rdi := by
  obtain ⟨final, he, rdi, rax⟩ := finished r bound budget (Nat.le_refl budget)
  obtain ⟨out, s', hr, hm⟩ := run_of_blocks agree budget 0 r s h initial #[] final he
  exact ⟨final, s', run_sound budget _ _ _ h #[] out _ hr, hm, rdi, rax⟩

open Veir.Data

/-- Unflagged width change for the shift amount. -/
@[expose] def resizeCount {k} (count : LLVM.Int k) (w : Nat) : LLVM.Int w :=
  if h : k < w then count.zext w false h
  else if h' : w < k then count.trunc w false false h'
  else count.cast (by omega)

private theorem resize_val {k} (b : BitVec k) (w : Nat) :
    resizeCount (.val b) w = .val (b.setWidth w) := by
  unfold resizeCount
  split
  · simp [LLVM.Int.zext, Id.run]
  split
  · simp [LLVM.Int.trunc, Id.run]
  · have : k = w := by omega
    subst k
    simp [LLVM.Int.cast_self]

/-- Typed arithmetic for the emitted INT_RIGHT. Include the intermediate
shift so the property rules out even masked poison. -/
@[expose] def guardedShift {w k} (a : LLVM.Int w) (b : LLVM.Int k) : LLVM.Int w × LLVM.Int w :=
  let ok := b.icmp (.val (BitVec.ofNat k w)) .ult
  let zero : LLVM.Int w := .val 0
  let amount := ok.select (resizeCount b w) zero
  let shifted := a.lshr amount
  (shifted, ok.select shifted zero)

private theorem lshr_val {w} (a b : BitVec w) (ok : b.toNat < w) :
    (LLVM.Int.val a).lshr (.val b) = .val (a >>> b.toNat) := by
  simp [LLVM.Int.lshr, Id.run, BitVec.lt_def, Nat.mod_eq_of_lt Nat.lt_two_pow_self, ok]

/-- An unsigned comparison on the full count precedes any truncation.
The count type must be able to represent the width of the shifted operand. -/
theorem shift_eq {n k} (a : BitVec (8 * n)) (b : BitVec k)
    (pos : 0 < n) (fits : 8 * n < 2 ^ k) :
    let (inner, value) := guardedShift (.val a) (.val b)
    inner ≠ .poison ∧ value.toNat? = some (Binary.INT_RIGHT.eval n a.toNat b.toNat) := by
  simp only [guardedShift, resize_val, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run,
    BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, LLVM.Int.select,
    Binary.eval]
  by_cases h : b.toNat < 8 * n
  · have ht : (b.setWidth (8 * n)).toNat = b.toNat := by
      simp [Nat.mod_eq_of_lt (Nat.lt_trans h Nat.lt_two_pow_self)]
    have hv := lshr_val a (b.setWidth (8 * n)) (by rw [ht]; exact h)
    simp [h, hv, ht, LLVM.Int.toNat?, Nat.shiftRight_eq_div_pow]
  · have hv := lshr_val a (0#(8 * n)) (by simp [pos])
    simp [h, hv, LLVM.Int.toNat?]

run_cmd do
  for name in [``run_sound, ``run_of_blocks, ``length_of_blocks, ``shift_eq] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end GhidraReplay

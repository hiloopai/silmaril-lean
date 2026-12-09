module

public import Length.Defs
import Length.Proofs.Bridge
import all Veir.IR.Attribute
import Silmaril.Machine.Ghidra.Backends.Thms

namespace GhidraReplay.Length.Proofs
open Veir Silmaril.Machine.Ghidra Varint
variable {ctx : WfIRContext OpCode} {fn : OperationPtr}

private theorem checked (c : inspect ctx.raw fn = expected) {pc} (hpc : pc ∈ pcs) :
    readBlock ctx.raw (label pc) (ops pc) = some (expectedBlock pc) := by
  have both := congrArg Image.blocks c
  simp only [inspect, expected, List.map_eq_map_iff] at both
  exact both pc hpc

public theorem valid (c : inspect ctx.raw fn = expected) {pc} (hpc : pc ∈ pcs) :
    (label pc).InBounds ctx.raw := by
  have cp := checked c hpc
  apply Classical.byContradiction
  intro h
  simp [readBlock, h] at cp

private theorem conforms (r : Regs) : RuntimeValue.ArrayConforms (encode r) abi := by
  refine ⟨rfl, fun i hi => ?_⟩
  change i < 7 at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem step (c : inspect ctx.raw fn = expected) (pc : Nat) (r : Regs) (s : InterpreterState ctx)
    (h : invariant pc r s) :
    ∃ i f t, code.find? (·.pc == pc) = some i ∧ i.step r = .ok f ∧ safe f ∧
      t.memory = s.memory ∧
      interpretBlock (label pc) (encode r) s (valid c h.1) = .ok (t, action f) := by
  obtain ⟨i, f, found, raw, edge, rows⟩ := local_step pc r s.memory h.1 h.2
  obtain ⟨t, mem, target⟩ := transfer (checked c h.1) (valid c h.1) s (encode r) (conforms r) rows
  exact ⟨i, f, t, found, raw, edge, mem, target⟩

public theorem blocks (c : inspect ctx.raw fn = expected) : BlocksAgree (ctx := ctx) code label invariant := by
  intro pc r s h i f inv hi hf
  obtain ⟨inst, flow, t, found, raw, edge, mem, ht⟩ := step c pc r s inv
  have : inst = i := Option.some.inj (found.symm.trans hi)
  subst inst
  have : flow = f := Except.ok.inj (raw.symm.trans hf)
  subst flow
  refine ⟨t, mem, ?_⟩
  cases f with
  | done _ => exact ht
  | next _ _ => exact ⟨valid c edge.1, edge, ht⟩

private theorem extend (pre : Trace) (pc : Nat) (r : Regs) (rows : List (Nat × Regs)) :
    pre ++ encodedTrace ((pc, r) :: rows) =
      pre.push (label pc, encode r) ++ encodedTrace rows := by
  apply Array.toList_inj.mp
  simp [encodedTrace]

public theorem trace (c : inspect ctx.raw fn = expected) (fuel pc : Nat) (r : Regs)
    (s : InterpreterState ctx) (h : invariant pc r s) (pre : Trace) :
    Matches s.memory pre (Backends.source code fuel pc r)
      (run fuel (label pc) (encode r) s (valid c h.1) pre) := by
  induction fuel generalizing pc r s pre with
  | zero => simp [Matches, Backends.source, Backends.walk, run, encodedTrace]
  | succ n ih =>
    obtain ⟨i, f, t, found, raw, edge, mem, veir⟩ := step c pc r s h
    have src : Backends.sourceStep code pc r = .ok (Backends.unpack f) := by
      simp [Backends.sourceStep, found, raw, Except.map]
    rw [run, veir]
    simp only [Backends.source, Backends.walk, src]
    cases f with
    | done q =>
      simp [Matches, Backends.unpack, action, extend]
      exact ⟨mem, rfl⟩
    | next dst q =>
      have ok := valid c edge.1
      have more := ih dst q t edge (pre.push (label pc, encode q))
      simp only [Matches, Backends.unpack, action, dite_eq_left ok, extend]
      rw [mem] at more
      exact more

public theorem finished (c : inspect ctx.raw fn = expected) (r : Regs) (hr : Backends.fits r)
    (s : InterpreterState ctx) (n : Nat) (enough : budget ≤ n) :
    let p := label 0
    let h := valid c (pc := 0) (by decide)
    ∃ final t, execute code n 0 r = .ok final ∧
      run n p (encode r) s h = .ok (encodedTrace (Backends.source code n 0 r).trace, some (t, encode final)) ∧
      interpretBlockCFG p (encode r) s h = .ok (t, encode final) ∧
      t.memory = s.memory ∧ final.rdi = 0 ∧ final.rax = groups 10 r.rdi := by
  obtain ⟨q, ran, rdi, rax⟩ := Varint.finished r hr.1 n enough
  have both := trace c n 0 r s ⟨by decide, hr⟩ #[]
  simp only [Matches, Backends.source_result, ran, Array.empty_append] at both
  obtain ⟨t, mem, ht⟩ := both
  exact ⟨q, t, ran, ht, run_sound n _ _ _ _ #[] _ _ ht, mem, rdi, rax⟩

end GhidraReplay.Length.Proofs

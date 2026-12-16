module

public import Silmaril.Machine.MachineIR.Leaves.Defs

public section
namespace Silmaril.Proofs.Machine.MachineIR.Leaves
open Silmaril.Machine.MachineIR
open Silmaril.Machine.MachineIR.Leaves
open Silmaril.X86 (Word Byte)
open Silmaril.Process (Memory)
open Silmaril.X86.Bir9 (Block Stmt E Env runStmts)
open Silmaril.Machine.Execution (run_succ run_zero)

private def after (s : State) (op : Op) (vs : List Word) (m : Memory) : State :=
  match op with
  | .bir b => ⟨{ s.cpu with core := (b.state ⟨s.cpu.core, vs, m, fun _ => 0⟩).core }, m⟩
  | .prim .. => s

/-- Replay one independently validated row at its current mapped offset. -/
private theorem step {s t : State} {image : List Byte} {base : Word} (r : Row) (o : Nat)
    (loaded : X86.Ext.Loaded s.memory base image) (pc : s.cpu.core.rip = base + BitVec.ofNat 64 o)
    (valid : legacyRow r = true) (pos : 0 < r.bytes.length) (fits : o + r.bytes.length ≤ image.length)
    (slice : (image.drop o).take r.bytes.length = r.bytes)
    (exec : r.op.eval s = .ok t) : X86.Str9FsXN.step s.legacy = some t.legacy := by
  refine (Silmaril.Machine.MachineIR.legacy_retirement r valid ?_ exec).1
  rw [pc, loaded.toNat_add (by omega), loaded.fetchBytes_sub pos fits, slice]

private theorem pop {s : State} {addr : Word} (h : saved s = some addr) :
    ret.op.eval s = .ok (after s ret.op [addr] s.memory) := by
  unfold saved at h
  simp only [ret, SQLite.lengthTest, List.getElem_cons_succ, List.getElem_cons_zero, Op.eval,
    Block.run, runStmts, Stmt.run, E.den, h]
  rfl

private theorem fetchField {s : State} {v : Word}
    (h : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 8 = some v) :
    load.op.eval s = .ok (after s load.op [v] s.memory) := by
  simp only [load, Op.eval, Block.run, runStmts, Stmt.run, E.den, h]
  rfl

private theorem writeOut {s : State} {m : Memory}
    (h : X86.Ext.storeN s.memory (s.cpu.core.read .rsi) 8 (s.cpu.core.read .rax) = some m) :
    store.op.eval s = .ok (after s store.op [] m) := by
  simp only [store, Op.eval, Block.run, runStmts, Stmt.run, E.den, h]
  rfl

theorem version_returns (s : State) {pc : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (bytes versionTable)) (slot : saved s = some pc) :
    ∃ t, Returns s t 2 pc 3054001 ∧ t.memory = s.memory := by
  let a := after s version.op [] s.memory
  let t := after a ret.op [pc] s.memory
  have first : X86.Str9FsXN.step s.legacy = some a.legacy :=
    step version 0 code (by simp) (by decide +kernel) (by decide) (by decide) rfl rfl
  have last : X86.Str9FsXN.step a.legacy = some t.legacy :=
    step ret 5 code rfl (by decide +kernel) (by decide) (by decide) rfl (pop slot)
  refine ⟨t, ⟨by simp only [run_succ, first, Option.bind_some, last, run_zero],
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl⟩
  intro r ra sp
  cases r <;> first | contradiction | rfl

theorem size_returns (s : State) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (bytes sizeTable)) (slot : saved s = some pc)
    (read : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 8 = some v)
    (write : s.memory.Permitted .write (s.cpu.core.read .rsi).toNat 8)
    (text : protectedSpan (s.cpu.core.read .rsi) s.cpu.core.rip 10)
    (stack : protectedSpan (s.cpu.core.read .rsi) (s.cpu.core.read .rsp) 8) :
    ∃ t, Returns s t 4 pc 0 ∧
      X86.Ext.Stored s.memory t.memory (s.cpu.core.read .rsi).toNat (X86.Ext.leBytes v 8) := by
  obtain ⟨m, wr, stored⟩ := X86.Ext.storeN_isSome (v := v) write
  have code' := code.of_stored stored (by rw [X86.Ext.length_leBytes]; exact text)
  let a := after s load.op [v] s.memory
  let b := after a store.op [] m
  let c := after b SQLite.clearEax [] m
  let t := after c ret.op [pc] m
  have slot' : saved c = some pc := by
    have frame := stored.readWith_disjoint .read (s.cpu.core.read .rsp).toNat 8
      (by rw [X86.Ext.length_leBytes]; exact stack)
    change (m.readWith .read (s.cpu.core.read .rsp).toNat 8).bind _ = some pc
    rw [frame]
    exact slot
  have h₁ : X86.Str9FsXN.step s.legacy = some a.legacy :=
    step load 0 code (by simp) (by decide +kernel) (by decide) (by decide) rfl (fetchField read)
  have h₂ : X86.Str9FsXN.step a.legacy = some b.legacy :=
    step store 4 code rfl (by decide +kernel) (by decide) (by decide) rfl (writeOut wr)
  have pc₂ : b.cpu.core.rip = s.cpu.core.rip + 7 := by
    change s.cpu.core.rip + 4 + 3 = _
    rw [BitVec.add_assoc]; rfl
  have h₃ : X86.Str9FsXN.step b.legacy = some c.legacy :=
    step zero 7 code' pc₂ (by decide +kernel) (by decide) (by decide) rfl
      (by rw [zero, ← SQLite.clearEax_eq]; rfl)
  have pc₃ : c.cpu.core.rip = s.cpu.core.rip + 9 := by
    change b.cpu.core.rip + 2 = _
    rw [pc₂, BitVec.add_assoc]; rfl
  have h₄ : X86.Str9FsXN.step c.legacy = some t.legacy :=
    step ret 9 code' pc₃ (by decide +kernel) (by decide) (by decide) rfl (pop slot')
  refine ⟨t, ⟨by simp only [run_succ, h₁, h₂, h₃, h₄, Option.bind_some, run_zero],
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, stored⟩
  intro r ra sp
  cases r <;> first | contradiction | rfl

private def testRdi : Row := (SQLite.lengthTest[1]'(by decide)).2
private def branch : Row := (SQLite.lengthTest[2]'(by decide)).2
private def read32 : Row := (SQLite.lengthTest[3]'(by decide)).2

private theorem readField {s : State} {v : Word}
    (h : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 4 = some v) :
    read32.op.eval s = .ok (after s read32.op [v] s.memory) := by
  simp only [read32, SQLite.lengthTest, List.getElem_cons_succ, List.getElem_cons_zero,
    Op.eval, Block.run, runStmts, Stmt.run, E.den, h]
  rfl

private theorem branch_eval {s : State} {b : Bool}
    (h : X86.Ext.Cond.e.eval s.cpu.core.flags = some b) :
    branch.op.eval s = .ok (after s branch.op [if b then 1 else 0] s.memory) := by
  simp only [branch, SQLite.lengthTest, List.getElem_cons_succ, List.getElem_cons_zero,
    Op.eval, Block.run, runStmts, Stmt.run, X86.Bir9.F.den, h]
  rfl

set_option maxHeartbeats 500000 in
theorem length_returns (s : State) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (bytes SQLite.lengthTest))
    (slot : saved s = some pc) (read : lengthResult s = some v) :
    ∃ t, Returns s t (lengthSteps s) pc v ∧ t.memory = s.memory := by
  let a := after s SQLite.clearEax [] s.memory
  let b := after a testRdi.op [] s.memory
  have h₁ : X86.Str9FsXN.step s.legacy = some a.legacy :=
    step zero 0 code (by simp) (by decide +kernel) (by decide) (by decide) rfl
      (by rw [zero, ← SQLite.clearEax_eq]; rfl)
  have h₂ : X86.Str9FsXN.step a.legacy = some b.legacy :=
    step testRdi 2 code rfl (by decide +kernel) (by decide) (by decide) rfl rfl
  have pc₂ : b.cpu.core.rip = s.cpu.core.rip + 5 := by
    change s.cpu.core.rip + 2 + 3 = _
    rw [BitVec.add_assoc]; rfl
  have cond : X86.Ext.Cond.e.eval b.cpu.core.flags = some (decide (s.cpu.core.read .rdi = 0)) := by
    change some (decide ((s.cpu.core.read .rdi).setWidth 64 &&&
      (s.cpu.core.read .rdi).setWidth 64 = 0)) = _
    simp
  have transfer (go : Bool) (flag : X86.Ext.Cond.e.eval b.cpu.core.flags = some go) :
      X86.Str9FsXN.step b.legacy =
        some (after b branch.op [if go then 1 else 0] s.memory).legacy :=
    step branch 5 code pc₂ (by decide +kernel) (by decide) (by decide) rfl (branch_eval flag)
  by_cases null : s.cpu.core.read .rdi = 0
  · simp only [lengthResult, null, ↓reduceIte, Option.some.injEq] at read
    subst v
    let c := after b branch.op [1] s.memory
    let t := after c ret.op [pc] s.memory
    have h₃ : X86.Str9FsXN.step b.legacy = some c.legacy := transfer true (by simp [cond, null])
    have pc₃ : c.cpu.core.rip = s.cpu.core.rip + 10 := by
      change b.cpu.core.rip + 5 = _
      rw [pc₂, BitVec.add_assoc]; rfl
    have h₄ : X86.Str9FsXN.step c.legacy = some t.legacy :=
      step ret 10 code pc₃ (by decide +kernel) (by decide) (by decide) rfl (pop slot)
    refine ⟨t, ⟨by simp only [lengthSteps, null, ↓reduceIte, run_succ, h₁, h₂, h₃, h₄,
      Option.bind_some, run_zero], rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl⟩
    intro r ra sp
    cases r <;> first | contradiction | rfl
  · simp only [lengthResult, null, ↓reduceIte, Option.map_eq_some_iff] at read
    obtain ⟨v, read, rfl⟩ := read
    let c := after b branch.op [0] s.memory
    let d := after c read32.op [v] s.memory
    let t := after d ret.op [pc] s.memory
    have h₃ : X86.Str9FsXN.step b.legacy = some c.legacy := transfer false (by rw [cond, decide_eq_false null])
    have pc₃ : c.cpu.core.rip = s.cpu.core.rip + 7 := by
      change b.cpu.core.rip + 2 = _
      rw [pc₂, BitVec.add_assoc]; rfl
    have h₄ : X86.Str9FsXN.step c.legacy = some d.legacy :=
      step read32 7 code pc₃ (by decide +kernel) (by decide) (by decide) rfl (readField read)
    have pc₄ : d.cpu.core.rip = s.cpu.core.rip + 10 := by
      change c.cpu.core.rip + 3 = _
      rw [pc₃, BitVec.add_assoc]; rfl
    have h₅ : X86.Str9FsXN.step d.legacy = some t.legacy :=
      step ret 10 code pc₄ (by decide +kernel) (by decide) (by decide) rfl (pop slot)
    refine ⟨t, ⟨by simp only [lengthSteps, null, ↓reduceIte, run_succ, h₁, h₂, h₃, h₄, h₅,
      Option.bind_some, run_zero], rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl⟩
    intro r ra sp
    cases r <;> first | contradiction | rfl

/-- Determinism and preservation of MXCSR recover the full machine state. -/
theorem checked_eq {s t u : State} {n : Nat} {pc v : Word} {table : Table}
    (ok : legacyTable table = true) (spec : Returns s t n pc v)
    (exec : run (checkedStep (lookup table)) n s = .ok (.ok u)) : u = t := by
  obtain ⟨retired, mxcsr⟩ := Silmaril.Machine.MachineIR.run_legacy table ok n exec
  have hu := Option.some.inj (retired.symm.trans spec.1)
  have hm := mxcsr.trans spec.2.2.2.2.1.symm
  rcases u with ⟨⟨g, x, c⟩, m⟩
  rcases t with ⟨⟨g', x', c'⟩, m'⟩
  cases hu
  cases hm
  rfl

end Silmaril.Proofs.Machine.MachineIR.Leaves

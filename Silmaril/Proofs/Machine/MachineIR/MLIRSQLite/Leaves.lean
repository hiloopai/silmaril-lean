module

public import Silmaril.Proofs.Machine.MachineIR.MLIRSQLite.Length

public section
namespace Silmaril.Machine.MachineIR.MLIRSQLite.Proofs

open Silmaril.X86 (Word Byte)
open Silmaril.SSA.SimpleProfiles

private theorem retire {s t : State} {pc : Word} {code : List Byte}
    (loaded : X86.Ext.Loaded s.memory pc code) (r : Row) (off : Nat)
    (atPC : s.cpu.core.rip = pc + BitVec.ofNat 64 off)
    (slice : (code.drop off).take r.bytes.length = r.bytes)
    (pos : 0 < r.bytes.length) (fit : off + r.bytes.length ≤ code.length)
    (checked : legacyRow r = true) (exec : r.op.eval s = .ok t) :
    X86.Str9FsXN.step s.legacy = some t.legacy := by
  have fetched := loaded.fetchBytes_sub pos fit
  rw [slice] at fetched
  have loc : s.cpu.core.rip.toNat = pc.toNat + off := by
    rw [atPC, loaded.toNat_add (by omega)]
  exact (legacy_retirement r checked (loc ▸ fetched) exec).1

private theorem pop {s : State} {ret : Word} (slot : saved s ret) :
    ∃ t, retRow.op.eval s = .ok t ∧ t.cpu.core.rip = ret ∧
      t.cpu.core.read .rsp = s.cpu.core.read .rsp + 8 ∧
      t.cpu.core.read .rax = s.cpu.core.read .rax ∧ t.memory = s.memory := by
  unfold saved at slot
  simp only [retRow, SQLite.lengthTest, List.getElem_cons_succ, List.getElem_cons_zero,
    Op.eval, X86.Bir9.Block.run, X86.Bir9.runStmts, X86.Bir9.Stmt.run, X86.Bir9.E.den, slot,
    Option.bind_some, X86.wordOfBytes?_encodeWords]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem version_return (s : State) (ret : Word) (slot : saved s ret)
    (loaded : X86.Ext.Loaded s.memory s.cpu.core.rip versionCode) :
    ∃ t : State, Execution.run X86.Str9FsXN.step 2 s.legacy = some t.legacy ∧
      t.cpu.core.rip = ret ∧ t.cpu.core.read .rsp = s.cpu.core.read .rsp + 8 ∧
      t.memory = s.memory ∧
      MLIR.SQLite.Pure.version.run .nil = .ok (.ok ((t.cpu.core.read .rax).setWidth 32)) := by
  have mov : ∃ u : State, versionMov.op.eval s = .ok u ∧
      u.cpu.core.rip = s.cpu.core.rip + 5 ∧ u.cpu.core.read .rax = 3054001 ∧
      u.cpu.core.read .rsp = s.cpu.core.read .rsp ∧ u.memory = s.memory :=
    ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨u, mv, pc, ax, sp, mem⟩ := mov
  obtain ⟨t, rt, rip, rsp, rax, same⟩ := pop (s := u) (by simpa [saved, sp, mem] using slot)
  have h₁ := retire loaded versionMov 0 (by simp) rfl (by decide) (by decide) (by decide +kernel) mv
  have h₂ := retire (s := u) (mem.symm ▸ loaded) retRow 5 pc rfl (by decide) (by decide)
    (by decide +kernel) rt
  refine ⟨t, ?_, rip, by rw [rsp, sp], same.trans mem, ?_⟩
  · simp only [Execution.run, h₁, h₂, Option.bind_some]
  · rw [rax, ax]
    exact MLIR.SQLite.Pure.version_run

private theorem load_step (s : State) (v : Word)
    (read : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 8 = some v) :
    ∃ u, sizeLoad.op.eval s = .ok u ∧ u.cpu.core.rip = s.cpu.core.rip + 4 ∧
      u.cpu.core.read .rax = v ∧ u.cpu.core.read .rsi = s.cpu.core.read .rsi ∧
      u.cpu.core.read .rsp = s.cpu.core.read .rsp ∧ u.memory = s.memory := by
  simp only [sizeLoad, Op.eval, X86.Bir9.Block.run, X86.Bir9.runStmts, X86.Bir9.Stmt.run,
    X86.Bir9.E.den, read]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem store_step (s : State) (after : Process.Memory)
    (write : X86.Ext.storeN s.memory (s.cpu.core.read .rsi) 8 (s.cpu.core.read .rax) = some after) :
    ∃ u, sizeStore.op.eval s = .ok u ∧ u.cpu.core.rip = s.cpu.core.rip + 3 ∧
      u.cpu.core.read .rsp = s.cpu.core.read .rsp ∧ u.memory = after := by
  simp only [sizeStore, Op.eval, X86.Bir9.Block.run, X86.Bir9.runStmts, X86.Bir9.Stmt.run,
    X86.Bir9.E.den, write]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem clear_step (s : State) :
    ∃ u, zeroRow.op.eval s = .ok u ∧ u.cpu.core.rip = s.cpu.core.rip + 2 ∧
      u.cpu.core.read .rsp = s.cpu.core.read .rsp ∧ u.cpu.core.read .rax = 0 ∧
      u.memory = s.memory := by
  rw [zeroRow, ← SQLite.clearEax_eq]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem size_return (s : State) (ret : Word) (g : Grants) (h : Heap)
    (slot : saved s ret) (image : X86.Ext.Loaded s.memory s.cpu.core.rip sizeCode)
    (data : Readable s.memory g h .i64 (s.cpu.core.read .rdi) 24) (safe : OutputSafe s g) :
    let p := s.cpu.core.read .rdi
    let out := s.cpu.core.read .rsi
    let v : Word := load h .i64 (p.toNat + 24)
    ∃ t : State, Execution.run X86.Str9FsXN.step 4 s.legacy = some t.legacy ∧
      t.cpu.core.rip = ret ∧ t.cpu.core.read .rsp = s.cpu.core.read .rsp + 8 ∧
      t.cpu.core.read .rax = 0 ∧ X86.Ext.Stored s.memory t.memory out.toNat (X86.Ext.leBytes v 8) ∧
      (MLIR.SQLite.run MLIR.SQLite.fileSize 1 (.cons p (.cons out .nil))).runMem g h =
        some (some (.cons 0#32 .nil), store h .i64 out.toNat v) := by
  intro p out v
  have read : X86.Ext.loadN s.memory (p + 24) 8 = some v := by
    have hr := read_word data
    change X86.Ext.loadN s.memory (p + 24) 8 = some (v.setWidth 64) at hr
    simpa using hr
  obtain ⟨after, write, stored⟩ := X86.Ext.storeN_isSome (v := v) safe.2.1
  have image' := image.of_stored stored (by rw [X86.Ext.length_leBytes]; exact safe.2.2.1)
  have stack' := stored.readWith_disjoint .read (s.cpu.core.read .rsp).toNat 8
    (by rw [X86.Ext.length_leBytes]; exact safe.2.2.2)
  obtain ⟨a, rd, pc₁, ax₁, si, sp₁, mem₁⟩ := load_step s v read
  obtain ⟨b, wr, pc₂, sp₂, mem₂⟩ := store_step a after (by rw [mem₁, si, ax₁]; exact write)
  obtain ⟨c, clr, pc₃, sp₃, ax₃, mem₃⟩ := clear_step b
  have saved' : saved c ret := by
    rw [saved, sp₃, sp₂, sp₁, mem₃, mem₂]
    exact stack'.trans slot
  obtain ⟨t, rt, rip, rsp, rax, mem₄⟩ := pop saved'
  have h₁ := retire image sizeLoad 0 (by simp) rfl (by decide) (by decide) (by decide +kernel) rd
  have h₂ := retire (s := a) (mem₁.symm ▸ image) sizeStore 4 pc₁ rfl (by decide) (by decide)
    (by decide +kernel) wr
  have h₃ := retire (s := b) (mem₂.symm ▸ image') zeroRow 7
    (by rw [pc₂, pc₁, BitVec.add_assoc]; rfl) rfl (by decide) (by decide) (by decide +kernel) clr
  have h₄ := retire (s := c) ((mem₃.trans mem₂).symm ▸ image') retRow 9
    (by rw [pc₃, pc₂, pc₁, BitVec.add_assoc, BitVec.add_assoc]; rfl)
    rfl (by decide) (by decide) (by decide +kernel) rt
  refine ⟨t, ?_, rip, by rw [rsp, sp₃, sp₂, sp₁], rax.trans ax₃, ?_, ?_⟩
  · simp only [Execution.run, h₁, h₂, h₃, h₄, Option.bind_some]
  · rw [mem₄, mem₃, mem₂]
    exact stored
  · rw [MLIR.SQLite.fileSize_ssa p out 0, fileSize_tree]
    simp only [memjrnlFileSize, readField, writeField, Tree.bind, Tree.runMem,
      p, out, ite_eq_left data.1, ite_eq_left safe.1, Nat.add_zero, v]

end Silmaril.Machine.MachineIR.MLIRSQLite.Proofs

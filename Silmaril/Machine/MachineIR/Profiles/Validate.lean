module

public import Silmaril.Machine.MachineIR.Profiles.Thms

/-! Proof-producing, per-input rewrites for complete machine leaves. The
proposer need only identify a candidate leaf. The checks inspect current
mappings, grants and input bytes without running the two programs. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Profiles
open Silmaril.SSA
open Silmaril.X86 (Word)
open Silmaril.Machine.MachineIR.Leaves

/-- Saved PC and machine result of a pure leaf. -/
def version? (s : State) : Option {pc : Word // ∃ t,
    Returns s t 2 pc 3054001 ∧ t.memory = s.memory ∧
    (SimpleProfiles.versionBody.tree ()).value = (t.cpu.core.read .rax).setWidth 32} :=
  if code : s.memory.fetchBytes s.cpu.core.rip.toNat 6 = some (bytes versionTable) then
    match slot : saved s with
    | none => none
    | some pc => some ⟨pc, version_profile s code slot⟩
  else none

/-- Saved PC and zero-extended result. No read obligation on the null arm. -/
def length? (s : State) (g : SimpleProfiles.Grants) : Option {ans : Word × Word // ∃ t,
    Returns s t (lengthSteps s) ans.1 ans.2 ∧ t.memory = s.memory ∧
    (SimpleProfiles.lengthBody.tree (s.cpu.core.read .rdi, ())).runMem g (heap s.memory) =
      some ((t.cpu.core.read .rax).setWidth 32, heap t.memory)} :=
  if code : s.memory.fetchBytes s.cpu.core.rip.toNat 11 = some (bytes MachineIR.SQLite.lengthTest) then
    if grant : s.cpu.core.read .rdi ≠ 0 → SimpleProfiles.Allowed g.reads .i32 (s.cpu.core.read .rdi) 24 then
      match slot : saved s, read : lengthResult s with
      | some pc, some v => some ⟨(pc, v), length_profile s g code slot read grant⟩
      | _, _ => none
    else none
  else none

/-- Saved PC and the exact value *written* to the output. Checks the
entire code and return-slot frame, even when the write is a self-copy. -/
def size? (s : State) (g : SimpleProfiles.Grants) : Option {ans : Word × Word // ∃ t,
    Returns s t 4 ans.1 0 ∧ X86.Ext.Stored s.memory t.memory (s.cpu.core.read .rsi).toNat
      (X86.Ext.leBytes ans.2 8) ∧
    (SimpleProfiles.fileSizeBody.tree (s.cpu.core.read .rdi, s.cpu.core.read .rsi, ())).runMem g
      (heap s.memory) = some ((t.cpu.core.read .rax).setWidth 32, heap t.memory)} :=
  let out := s.cpu.core.read .rsi
  if ok : s.memory.fetchBytes s.cpu.core.rip.toNat 10 = some (bytes sizeTable) ∧
      s.memory.checkSpan .write out.toNat 8 = true ∧
      protectedSpan out s.cpu.core.rip 10 ∧ protectedSpan out (s.cpu.core.read .rsp) 8 ∧
      SimpleProfiles.Allowed g.reads .i64 (s.cpu.core.read .rdi) 24 ∧
      SimpleProfiles.Allowed g.writes .i64 out 0 then
    match slot : saved s, read : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 8 with
    | some pc, some v => some ⟨(pc, v), size_profile s g ok.1 slot read ok.2.1
        ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2⟩
    | _, _ => none
  else none

end Silmaril.Machine.MachineIR.Profiles

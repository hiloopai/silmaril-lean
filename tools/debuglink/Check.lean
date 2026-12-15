module

meta import Lean
import Silmaril.Machine.X86.Debuglink.Thms
meta import Silmaril.Machine.X86.Debuglink.Defs

open Silmaril.X86 Silmaril.X86.Debuglink

-- Load private imports transitively too, including proof bodies.
open Lean in
#eval show MetaM Unit from do
  let env ← importModules #[{ module := `Silmaril.Machine.X86.Debuglink.Thms }] {}
  for mod in env.header.moduleNames do
    let name := mod.toString.toLower
    if name.startsWith "silmaril." &&
        ["ghidra", "sleigh", "vex", "sqlite", "oracle", "sail", "acl2"].any (name.contains ·) then
      throwError "unexpected proof dependency {mod}"
  for n in [``addNumbers, ``returns, ``Post.sum_mod, ``writes_exact, ``caller_valid] do
    let axs ← withEnv env (collectAxioms n)
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses {ax}"
    IO.println s!"{n} uses {axs.toList}"

example : bytes.length = 24 := rfl

-- Exercise the unified machine independently of the proof.
private def finish (m : MState) : Option Ext.Outcome := do
  let mid ← Silmaril.Machine.Execution.run (Ext.stepOpt 0x118a) 9 m
  return Ext.step 0x118a mid

private def result (m : MState) : Option Word := do
  let .returned t ← finish m | none
  guard (t.core.rip == 0x118a && sp t == sp m + 8 &&
    t.core.read .rbp == m.core.read .rbp &&
    t.memory.readBytes (sp m) 8 == m.memory.readBytes (sp m) 8)
  return t.core.read .rax

private def small := caller 7 3 0x118a

#guard result small == some 10
#guard result (caller 0xabcdef01ffffffff 0x8765432100000001 0x118a) == some 0
#guard result (caller 0x7fffffff 1 0x118a) == some 0x80000000

-- ADD EAX,EDX → SUB EAX,EDX. EAX contains the second argument.
private def sub : MState :=
  { small with memory.bytes := small.memory.bytes.insert 0x115d 0x29 }

#guard sub.memory.fetchBytes 0x1149 24 != some bytes
#guard result sub == some 0xfffffffc

-- Missing backing for RET and for the caller link both prevent return.
#guard finish { small with memory.bytes := small.memory.bytes.erase 0x1160 } matches some .fetchFault
#guard finish { small with memory.bytes := small.memory.bytes.erase 0x8008 } matches some (.dataFault .ret)

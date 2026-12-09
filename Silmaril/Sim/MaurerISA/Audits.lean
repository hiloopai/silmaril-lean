module

meta import Silmaril.Sim.MaurerISA.Examples.Defs
import all Silmaril.Sim.MaurerISA.Aliases.Checks
import all Silmaril.Sim.MaurerISA.Aliases.Defs
import all Silmaril.Sim.MaurerISA.Aliases.Thms
import all Silmaril.Proofs.Sim.MaurerISA.Aliases.Singleton
import all Silmaril.Sim.MaurerISA.Defs
import all Silmaril.Sim.MaurerISA.Examples.Defs
import all Silmaril.Sim.MaurerISA.Examples.Thms
import all Silmaril.Sim.MaurerISA.Fragment.Defs
import all Silmaril.Sim.MaurerISA.Fragment.Thms
import all Silmaril.Sim.MaurerISA.RV64.Defs
import all Silmaril.Sim.MaurerISA.RV64.Thms
import all Silmaril.Sim.MaurerISA.Thms
import all Silmaril.Sim.MaurerISA.X64.Defs
import all Silmaril.Sim.MaurerISA.X64.Thms
import all Silmaril.Proofs.Sim.MaurerISA.Examples
import all Silmaril.Proofs.Sim.MaurerISA.Execution
import Lean

/-! Executable checks of the loaded programs, faults, and UB. Audit the
transitive axioms of the bridge, including private proof dependencies. -/

open Silmaril.Sim.MaurerISA

section RV

open RV64 RV64.Example

#guard bytes == [0x13, 0x05, 0x80, 0x02, 0x13, 0x05, 0x25, 0x00]
#guard answer (isa.clocked.run [(), ()] (store (.live initial))) == some 42#64
#guard ((isa.fragment base).run word (store (.live initial))).map answer == some (some 42#64)
#guard ((isa.fragment base).step .ebreak (store (.live initial))).isNone
#guard match read (isa.decoded.run [.ebreak, .ebreak] (store (.live initial))) with
  | .halt _ .stopped => true
  | _ => false
#guard match read (isa.decoded.step (.load .ld 0 0 1) (store (.live initial))) with
  | .halt _ (.dataMisaligned _ addr) => addr == 1
  | _ => false
#guard match read (isa.clocked.run [(), (), ()] (store (.live initial))) with
  | .halt s .fetchFault => s.core.read 10 == 42
  | _ => false

end RV

section X

open X64 X64.Example

#guard bytes == [0x48, 0xC7, 0xC0, 40, 0, 0, 0, 0x48, 0x81, 0xC0, 2, 0, 0, 0]
#guard answer ((isa 0).clocked.run [(), ()] (store (.live initial))) == some 42#64
#guard (((isa 0).fragment base).run word (store (.live initial))).map answer == some (some 42#64)
#guard (((isa 0).fragment base).step .ud2 (store (.live initial))).isNone
#guard match read ((isa 0).decoded.run [.ud2, .ret] (store (.live initial))) with
  | .halt _ .trapped => true
  | _ => false
#guard match read ((isa 0).decoded.step (.div .q false (.reg .rax)) (store (.live initial))) with
  | .halt _ .divideFault => true
  | _ => false
#guard match read ((isa 0).decoded.step (.jcc .e 0) (store (.live initial))) with
  | .halt _ (.undefinedCondition .e) => true
  | _ => false

end X

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Sim.MaurerISA).isPrefixOf owner ||
        (`Silmaril.Proofs.Sim.MaurerISA).isPrefixOf owner do continue
    for ax in ← collectAxioms n do
      unless permitted.contains ax do throwError "{n} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No Maurer ISA declarations found"
  logInfo m!"Audited {count} declarations using {used.toList}"

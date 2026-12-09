module

public import Silmaril.Logic.ACL2.Standard.BitSelection.Thms
public import Silmaril.Logic.ACL2.Standard.FixedWidth.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.MsWriter.Thms
public import Silmaril.Logic.ACL2.X86Run.Status.Rip.Thms
public import Silmaril.Logic.ACL2.X86Run.Status.Peripherals.Check
import Silmaril.Logic.ACL2.X86Run.Status.Peripherals.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.Sib.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.OpcodeModrm.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Frontier

open Standard

/-- The complete set of installed entries of the pinned, arity-indexed step frontier. -/
theorem installed_exact : installedEntries =
    [(⟨"ACL2", "MV-NTH"⟩, 2), (⟨"BITOPS", "PART-SELECT-LOW-HIGH$INLINE"⟩, 3),
      (⟨"COMMON-LISP", "EQL"⟩, 2), (⟨"COMMON-LISP", "NOT"⟩, 1),
      (⟨"X86ISA", "!EVEX-PREFIXES->BYTE0$INLINE"⟩, 2), (⟨"X86ISA", "!EVEX-PREFIXES->BYTE1$INLINE"⟩, 2),
      (Status.InhibitWriter.writeName, 2), (Status.MsWriter.writeName, 2),
      (⟨"X86ISA", "!VEX-PREFIXES->BYTE0$INLINE"⟩, 2), (⟨"X86ISA", "!VEX-PREFIXES->BYTE1$INLINE"⟩, 2),
      (⟨"X86ISA", "ADD-TO-*IP$INLINE"⟩, 4), (Status.appViewName, 1),
      (⟨"X86ISA", "ENABLE-PERIPHERALS"⟩, 1), (⟨"X86ISA", "FAULT"⟩, 1), (⟨"X86ISA", "HANDLE-EXCEPTIONS"⟩, 1),
      (⟨"X86ISA", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩, 1), (⟨"X86ISA", "MS"⟩, 1),
      (⟨"X86ISA", "ONE-BYTE-OPCODE-MODR/M-P$INLINE"⟩, 2), (⟨"X86ISA", "PREFIXES->ADR$INLINE"⟩, 1),
      (⟨"X86ISA", "PREFIXES->NUM$INLINE"⟩, 1), (⟨"X86ISA", "PREFIXES->NXT$INLINE"⟩, 1),
      (⟨"X86ISA", "READ-*IP$INLINE"⟩, 2), (⟨"X86ISA", "RIP"⟩, 1),
      (⟨"X86ISA", "SELECT-ADDRESS-SIZE$INLINE"⟩, 3),
      (⟨"X86ISA", "X86-DECODE-SIB-P"⟩, 2), (Status.Peripherals.name, 1),
      (⟨"X86ISA", "X86-OPERATION-MODE"⟩, 1)] := by decide

/-- The caller supplies exactly these pairs in the residual step frontier. -/
theorem remaining_entries_exact : remainingEntries =
    [(⟨"X86ISA", "EVEX-DECODE-AND-EXECUTE"⟩, 7),
      (⟨"X86ISA", "GET-PREFIXES"⟩, 6),
      (⟨"X86ISA", "HANDLE-FAULTS"⟩, 1),
      (⟨"X86ISA", "ONE-BYTE-OPCODE-EXECUTE"⟩, 9),
      (⟨"X86ISA", "RME08$INLINE"⟩, 5),
      (⟨"X86ISA", "VEX-DECODE-AND-EXECUTE"⟩, 7)] := by decide

/-- Restoring the unary peripheral binding recovers the prior ordered frontier. -/
theorem remaining_delta : remainingEntries ++ [(Status.Peripherals.name, 1)] =
    [(⟨"X86ISA", "EVEX-DECODE-AND-EXECUTE"⟩, 7),
      (⟨"X86ISA", "GET-PREFIXES"⟩, 6),
      (⟨"X86ISA", "HANDLE-FAULTS"⟩, 1),
      (⟨"X86ISA", "ONE-BYTE-OPCODE-EXECUTE"⟩, 9),
      (⟨"X86ISA", "RME08$INLINE"⟩, 5),
      (⟨"X86ISA", "VEX-DECODE-AND-EXECUTE"⟩, 7),
      (⟨"X86ISA", "X86-EXEC-PERIPHERALS"⟩, 1)] := by decide

theorem remaining_exact (entry : Name × Nat) :
    remaining.arity entry.1 = some entry.2 ↔ entry ∈ remainingEntries := by
  simp only [remaining, Option.filter_eq_some_iff, X86Step.frontier_exact,
    remainingEntries, List.mem_filter]

theorem remaining_iff (entry : Name × Nat) :
    remaining.arity entry.1 = some entry.2 ↔
      entry ∈ X86Step.frontierEntries ∧ entry ∉ installedEntries := by
  cases h : fixedBinding entry.1 entry.2 <;>
    simp [remaining_exact, remainingEntries, installedEntries, h]

theorem remaining_count : remainingEntries.length = 6 := by simp [remaining_entries_exact]

theorem extend_of_fixed (bindings : Bindings) {k : Nat} (f : X86Step.frontier.Symbol k)
    {op : (Fin k → Object) → Object} (h : fixedBinding f.val k = some op) (args : Fin k → Object) :
    extend bindings f args = op args := by
  unfold extend
  split <;> simp_all

/-- Extension preserves the supplied denotation at each remaining symbol. -/
theorem extend_of_remaining (bindings : Bindings) {k : Nat} (f : remaining.Symbol k)
    (args : Fin k → Object) : extend bindings (remainingInclusion.symbol f) args = bindings f args := by
  have h : fixedBinding f.val k = none := Option.isNone_iff_eq_none.mp (Option.filter_eq_some_iff.mp f.property).2
  unfold extend
  split <;> simp_all [Signature.Hom.symbol]

theorem fault_agrees (bindings : Bindings) (x86 : Object) :
    extend bindings (⟨faultName, by decide⟩ : X86Step.frontier.Symbol 1) (fun _ => x86) =
      (machineBindings bindings).admittedModel.interpret
        (declaration.inclusion.symbol faultSymbol) (fun _ => x86) := rfl

theorem ms_agrees (bindings : Bindings) (x86 : Object) :
    extend bindings (⟨msName, by decide⟩ : X86Step.frontier.Symbol 1) (fun _ => x86) =
      (machineBindings bindings).admittedModel.interpret
        (declaration.inclusion.symbol msSymbol) (fun _ => x86) := rfl

/-- The installed persistent APP-VIEW satisfies its public logical equation on every object. -/
theorem appView_agrees (bindings : Bindings) (x86 : Object) :
    extend bindings (⟨Status.appViewName, by decide⟩ : X86Step.frontier.Symbol 1) (fun _ => x86) =
      Status.AppView.eval Status.AppView.Source.appViewFormals Status.AppView.Source.appView
        (by decide) (fun _ => x86) :=
  Status.AppView.appView_equation x86

theorem enablePeripherals_agrees (bindings : Bindings) (x86 : Object) :
    extend bindings (⟨Status.BooleanReaders.enablePeripheralsName, by decide⟩ : X86Step.frontier.Symbol 1)
        (fun _ => x86) =
      Status.AppView.eval Status.BooleanReaders.Source.enablePeripheralsFormals
        Status.BooleanReaders.Source.enablePeripherals (by decide) (fun _ => x86) :=
  Status.BooleanReaders.enablePeripherals_equation x86

theorem handleExceptions_agrees (bindings : Bindings) (x86 : Object) :
    extend bindings (⟨Status.BooleanReaders.handleExceptionsName, by decide⟩ : X86Step.frontier.Symbol 1)
        (fun _ => x86) =
      Status.AppView.eval Status.BooleanReaders.Source.handleExceptionsFormals
        Status.BooleanReaders.Source.handleExceptions (by decide) (fun _ => x86) :=
  Status.BooleanReaders.handleExceptions_equation x86

theorem inhibitInterrupts_agrees (bindings : Bindings) (x86 : Object) :
    extend bindings (⟨Status.BooleanReaders.inhibitInterruptsName, by decide⟩ : X86Step.frontier.Symbol 1)
        (fun _ => x86) =
      Status.AppView.eval Status.BooleanReaders.Source.inhibitInterruptsFormals
        Status.BooleanReaders.Source.inhibitInterrupts (by decide) (fun _ => x86) :=
  Status.BooleanReaders.inhibitInterrupts_equation x86

theorem inhibitWriter_agrees (bindings : Bindings) (value state : Object) :
    extend bindings (⟨Status.InhibitWriter.writeName, by decide⟩ : X86Step.frontier.Symbol 2) ![value, state] =
      Status.InhibitWriter.eval Status.InhibitWriter.selectedFix
        Status.InhibitWriter.Source.writeFormals Status.InhibitWriter.Source.write
        (by decide) ![value, state] :=
  Status.InhibitWriter.write_equation value state

theorem msWriter_agrees (bindings : Bindings) (value state : Object) :
    extend bindings (⟨Status.MsWriter.writeName, by decide⟩ : X86Step.frontier.Symbol 2) ![value, state] =
      Status.MsWriter.eval Status.InhibitWriter.selectedFix
        Status.MsWriter.Source.writeFormals Status.MsWriter.Source.write
        (by decide) ![value, state] :=
  Status.MsWriter.write_equation value state

theorem rip_agrees (bindings : Bindings) (x86 : Object) :
    extend bindings (⟨Status.Rip.readName, by decide⟩ : X86Step.frontier.Symbol 1) (fun _ => x86) =
      Status.Rip.eval Status.Rip.Source.readFormals Status.Rip.Source.read (by decide) (fun _ => x86) :=
  Status.Rip.read_equation x86

/-- The selected declaration agrees with its translated logical body on all arguments. -/
theorem partSelectLowHigh_agrees (bindings : Bindings) (args : Fin 3 → Object) :
    extend bindings (⟨partSelectLowHighName, by decide⟩ : X86Step.frontier.Symbol 3) args =
      BitSelection.Source.partSelectLowHigh (args 0) (args 1) (args 2) :=
  Object.partSelectLowHigh_source _ _ _

theorem prefixesAdr_agrees (bindings : Bindings) (args : Fin 1 → Object) :
    extend bindings (⟨prefixesAdrName, by decide⟩ : X86Step.frontier.Symbol 1) args =
      FixedWidth.Source.prefixesAdr (args 0) :=
  Object.prefixesAdr_source _

theorem prefixesNum_agrees (bindings : Bindings) (args : Fin 1 → Object) :
    extend bindings (⟨prefixesNumName, by decide⟩ : X86Step.frontier.Symbol 1) args =
      FixedWidth.Source.prefixesNum (args 0) :=
  Object.prefixesNum_source _

theorem prefixesNxt_agrees (bindings : Bindings) (args : Fin 1 → Object) :
    extend bindings (⟨prefixesNxtName, by decide⟩ : X86Step.frontier.Symbol 1) args =
      FixedWidth.Source.prefixesNxt (args 0) :=
  Object.prefixesNxt_source _

theorem sib_agrees (bindings : Bindings) (byte address16 : Object) :
    extend bindings (⟨Sib.predicateName, by decide⟩ : X86Step.frontier.Symbol 2) ![byte, address16] =
      Sib.eval Sib.Source.predicateFormals Sib.Source.predicate (by decide) ![byte, address16] :=
  Sib.predicate_equation byte address16

theorem evexByte0_agrees (bindings : Bindings) (value packed : Object) :
    extend bindings (⟨PackedSetters.evexByte0Name, by decide⟩ : X86Step.frontier.Symbol 2) ![value, packed] =
      PackedSetters.eval PackedSetters.Source.evexByte0Formals PackedSetters.Source.evexByte0
        (by decide) ![value, packed] :=
  PackedSetters.evexByte0_equation value packed

theorem evexByte1_agrees (bindings : Bindings) (value packed : Object) :
    extend bindings (⟨PackedSetters.evexByte1Name, by decide⟩ : X86Step.frontier.Symbol 2) ![value, packed] =
      PackedSetters.eval PackedSetters.Source.evexByte1Formals PackedSetters.Source.evexByte1
        (by decide) ![value, packed] :=
  PackedSetters.evexByte1_equation value packed

theorem vexByte0_agrees (bindings : Bindings) (value packed : Object) :
    extend bindings (⟨PackedSetters.vexByte0Name, by decide⟩ : X86Step.frontier.Symbol 2) ![value, packed] =
      PackedSetters.eval PackedSetters.Source.vexByte0Formals PackedSetters.Source.vexByte0
        (by decide) ![value, packed] :=
  PackedSetters.vexByte0_equation value packed

theorem vexByte1_agrees (bindings : Bindings) (value packed : Object) :
    extend bindings (⟨PackedSetters.vexByte1Name, by decide⟩ : X86Step.frontier.Symbol 2) ![value, packed] =
      PackedSetters.eval PackedSetters.Source.vexByte1Formals PackedSetters.Source.vexByte1
        (by decide) ![value, packed] :=
  PackedSetters.vexByte1_equation value packed

theorem selectAddressSize_agrees (bindings : Bindings) (mode override state : Object) :
    extend bindings (⟨AddressSize.selectName, by decide⟩ : X86Step.frontier.Symbol 3)
        ![mode, override, state] =
      AddressSize.eval AddressSize.Source.selectFormals AddressSize.Source.select
        (by decide) ![mode, override, state] :=
  AddressSize.select_equation mode override state

theorem operationMode_agrees (bindings : Bindings) (state : Object) :
    extend bindings (⟨OperationMode.modeName, by decide⟩ : X86Step.frontier.Symbol 1) (fun _ => state) =
      OperationMode.eval OperationMode.Source.modeFormals OperationMode.Source.mode
        (by decide) (fun _ => state) :=
  OperationMode.mode_equation state

theorem readIp_agrees (bindings : Bindings) (mode state : Object) :
    extend bindings (⟨ReadIp.readName, by decide⟩ : X86Step.frontier.Symbol 2) ![mode, state] =
      ReadIp.eval ReadIp.Source.readFormals ReadIp.Source.read (by decide) ![mode, state] :=
  ReadIp.read_equation mode state

theorem addIp_agrees (bindings : Bindings) (mode ip delta state : Object) :
    extend bindings (⟨AddIp.addName, by decide⟩ : X86Step.frontier.Symbol 4) ![mode, ip, delta, state] =
      AddIp.eval AddIp.Source.addFormals AddIp.Source.add (by decide) ![mode, ip, delta, state] :=
  AddIp.add_equation mode ip delta state

theorem opcodeModrm_agrees (bindings : Bindings) (mode opcode : Object) :
    extend bindings (⟨OpcodeModrm.queryName, by decide⟩ : X86Step.frontier.Symbol 2) ![mode, opcode] =
      OpcodeModrm.eval OpcodeModrm.Source.queryFormals OpcodeModrm.Source.query
        (by decide) ![mode, opcode] :=
  OpcodeModrm.query_equation mode opcode

theorem peripherals_agrees (bindings : Bindings) (state : Object) :
    extend bindings (⟨Status.Peripherals.name, by decide⟩ : X86Step.frontier.Symbol 1) (fun _ => state) =
      Status.PeripheralClock.evalPeripherals Status.Peripherals.translatedBuffers state :=
  Status.Peripherals.execute_equation state

/-- The run model interprets the step as the original checked body with the completed frontier. -/
theorem step_defining_equation (bindings : Bindings) (x86 : Object) :
    (machineBindings bindings).admittedModel.interpret
        (declaration.inclusion.symbol stepSymbol) (fun _ => x86) =
      X86Step.definition.body.eval (extend bindings) (fun _ => x86) :=
  WithStep.step_defining_equation (extend bindings) x86

theorem run_equation_holds (bindings : Bindings) :
    (declaration.equation runSymbol).Holds (machineBindings bindings).admittedModel :=
  WithStep.run_equation_holds (extend bindings)

theorem halted_holds (bindings : Bindings) : halted.Holds (machineBindings bindings).admittedModel :=
  WithStep.halted_holds (extend bindings)

end Silmaril.Logic.ACL2.X86Run.WithStep.Frontier

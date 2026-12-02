module

import Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Thms
import Silmaril.Logic.ACL2.X86Schema.AppView.Source
-- Expose the natural bitwise definitions for kernel reduction of the packed observations.
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Nat.Bits
import Lean

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests

open Standard Status.BooleanReaders

private def appViewSymbol : X86Step.frontier.Symbol 1 := ⟨Status.appViewName, by decide⟩
private def enableSymbol : X86Step.frontier.Symbol 1 := ⟨enablePeripheralsName, by decide⟩
private def exceptionsSymbol : X86Step.frontier.Symbol 1 := ⟨handleExceptionsName, by decide⟩
private def inhibitSymbol : X86Step.frontier.Symbol 1 := ⟨inhibitInterruptsName, by decide⟩
private def faultSymbol : X86Step.frontier.Symbol 1 := ⟨faultName, by decide⟩
private def msSymbol : X86Step.frontier.Symbol 1 := ⟨msName, by decide⟩
private def mvNthSymbol : X86Step.frontier.Symbol 2 := ⟨⟨"ACL2", "MV-NTH"⟩, by decide⟩
private def eqlSymbol : X86Step.frontier.Symbol 2 := ⟨⟨"COMMON-LISP", "EQL"⟩, by decide⟩
private def notSymbol : X86Step.frontier.Symbol 1 := ⟨⟨"COMMON-LISP", "NOT"⟩, by decide⟩
private def prefixesAdrSymbol : X86Step.frontier.Symbol 1 := ⟨prefixesAdrName, by decide⟩
private def prefixesNumSymbol : X86Step.frontier.Symbol 1 := ⟨prefixesNumName, by decide⟩
private def prefixesNxtSymbol : X86Step.frontier.Symbol 1 := ⟨prefixesNxtName, by decide⟩
private def sibSymbol : X86Step.frontier.Symbol 2 := ⟨Sib.predicateName, by decide⟩
private def evexByte0Symbol : X86Step.frontier.Symbol 2 := ⟨PackedSetters.evexByte0Name, by decide⟩
private def evexByte1Symbol : X86Step.frontier.Symbol 2 := ⟨PackedSetters.evexByte1Name, by decide⟩
private def vexByte0Symbol : X86Step.frontier.Symbol 2 := ⟨PackedSetters.vexByte0Name, by decide⟩
private def vexByte1Symbol : X86Step.frontier.Symbol 2 := ⟨PackedSetters.vexByte1Name, by decide⟩
private def addressSizeSymbol : X86Step.frontier.Symbol 3 := ⟨AddressSize.selectName, by decide⟩
private def operationModeSymbol : X86Step.frontier.Symbol 1 := ⟨OperationMode.modeName, by decide⟩
private def readIpSymbol : X86Step.frontier.Symbol 2 := ⟨ReadIp.readName, by decide⟩
private def addIpSymbol : X86Step.frontier.Symbol 4 := ⟨AddIp.addName, by decide⟩
private def opcodeModrmSymbol : X86Step.frontier.Symbol 2 := ⟨OpcodeModrm.queryName, by decide⟩

set_option maxRecDepth 2048 in
example (bindings : Bindings) :
    OpcodeModrm.Source.observations.all (fun (mode, opcode, result) =>
      decide (extend bindings opcodeModrmSymbol ![mode, opcode] = result)) = true := by
  change OpcodeModrm.Source.observations.all (fun (mode, opcode, result) =>
    decide (OpcodeModrm.query mode opcode = result)) = true
  decide +kernel

example : OpcodeModrm.Source.arrayObservations.all (fun (array, index, result) =>
    decide (OpcodeModrm.aref1 .nil array index = result)) = true := by decide +kernel

example : (fixedBinding ⟨"ACL2", "ONE-BYTE-OPCODE-MODR/M-P$INLINE"⟩ 2).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "ONE-BYTE-OPCODE-MODR/M-P"⟩ 2).isNone = true := rfl
example : (fixedBinding OpcodeModrm.queryName 1).isNone = true := rfl
example : (fixedBinding ⟨"ACL2", "AREF1"⟩ 3).isNone = true := rfl
example : remaining.arity OpcodeModrm.queryName = none := by decide

example (bindings : Bindings) :
    AddIp.Source.observations.all (fun (mode, ip, delta, state, limit, result) =>
      decide (AddIp.segmentLimit (.integer 1) state = limit ∧
        extend bindings addIpSymbol ![mode, ip, delta, state] = result)) = true := by
  change AddIp.Source.observations.all (fun (mode, ip, delta, state, limit, result) =>
    decide (AddIp.segmentLimit (.integer 1) state = limit ∧ AddIp.add mode ip delta state = result)) = true
  decide +kernel

example : AddIp.Source.canonicalObservations.all (fun (value, result) =>
    decide (AddIp.canonical value = result)) = true := by decide +kernel

example : (fixedBinding ⟨"ACL2", "ADD-TO-*IP$INLINE"⟩ 4).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "ADD-TO-*IP"⟩ 4).isNone = true := rfl
example : (fixedBinding AddIp.addName 3).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "SEG-HIDDEN-LIMITI"⟩ 2).isNone = true := rfl
example : remaining.arity AddIp.addName = none := by decide

example (bindings : Bindings) :
    ReadIp.Source.observations.all (fun (mode, state, rip, attributes, result) =>
      decide (Status.Rip.read state = rip ∧ AddressSize.segmentAttribute (.integer 1) state = attributes ∧
        extend bindings readIpSymbol ![mode, state] = result)) = true := by
  change ReadIp.Source.observations.all (fun (mode, state, rip, attributes, result) =>
    decide (Status.Rip.read state = rip ∧ AddressSize.segmentAttribute (.integer 1) state = attributes ∧
      ReadIp.read mode state = result)) = true
  decide +kernel

example : ReadIp.Source.widthObservations.all (fun (value, narrow, wide) =>
    decide (ReadIp.n16 value = narrow ∧ ReadIp.n32 value = wide)) = true := by decide +kernel

example : (fixedBinding ⟨"ACL2", "READ-*IP$INLINE"⟩ 2).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "READ-*IP"⟩ 2).isNone = true := rfl
example : (fixedBinding ReadIp.readName 1).isNone = true := rfl
example : remaining.arity ReadIp.readName = none := by decide

example (bindings : Bindings) :
    OperationMode.Source.observations.all (fun (state, efer, cs, mode64, result) =>
      decide (OperationMode.msr (.integer 0) state = efer ∧ AddressSize.segmentAttribute (.integer 1) state = cs ∧
        OperationMode.mode64 state = mode64 ∧ extend bindings operationModeSymbol (fun _ => state) = result)) =
      true := by
  change OperationMode.Source.observations.all (fun (state, efer, cs, mode64, result) =>
    decide (OperationMode.msr (.integer 0) state = efer ∧ AddressSize.segmentAttribute (.integer 1) state = cs ∧
      OperationMode.mode64 state = mode64 ∧ OperationMode.mode state = result)) = true
  decide +kernel

example : OperationMode.Source.projectionObservations.all (fun (input, n12, csL, lma) =>
    decide (OperationMode.n12 input = n12 ∧ OperationMode.descriptorL input = csL ∧
      OperationMode.eferLma input = lma)) = true := by decide +kernel

example : OperationMode.Source.readObservations.all (fun (index, state, expected) =>
    decide (OperationMode.msr index state = expected)) = true := by decide +kernel

example : (fixedBinding ⟨"ACL2", "X86-OPERATION-MODE"⟩ 1).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "X86-OPERATION-MODE$INLINE"⟩ 1).isNone = true := rfl
example : (fixedBinding OperationMode.modeName 2).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "64-BIT-MODEP"⟩ 1).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "MSRI"⟩ 2).isNone = true := rfl
example : remaining.arity OperationMode.modeName = none := by decide

example (bindings : Bindings) :
    AddressSize.Source.observations.all (fun (mode, override, state, attr, d, result) =>
      decide (AddressSize.segmentAttribute (.integer 1) state = attr ∧ AddressSize.descriptorD attr = d ∧
        extend bindings addressSizeSymbol ![mode, override, state] = result)) = true := by
  change AddressSize.Source.observations.all (fun (mode, override, state, attr, d, result) =>
    decide (AddressSize.segmentAttribute (.integer 1) state = attr ∧ AddressSize.descriptorD attr = d ∧
      AddressSize.select mode override state = result)) = true
  decide +kernel

example : AddressSize.Source.projectionObservations.all (fun (attr, d) =>
    decide (AddressSize.descriptorD attr = d)) = true := by decide +kernel

example : (fixedBinding ⟨"ACL2", "SELECT-ADDRESS-SIZE$INLINE"⟩ 3).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "SELECT-ADDRESS-SIZE"⟩ 3).isNone = true := rfl
example : (fixedBinding AddressSize.selectName 2).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "SEG-HIDDEN-ATTRI"⟩ 2).isNone = true := rfl
example : remaining.arity AddressSize.selectName = none := by decide

example (bindings : Bindings) :
    PackedSetters.Source.observations.all (fun (value, packed, e0, e1, v0, v1) =>
      decide (extend bindings evexByte0Symbol ![value, packed] = e0 ∧
        extend bindings evexByte1Symbol ![value, packed] = e1 ∧
        extend bindings vexByte0Symbol ![value, packed] = v0 ∧
        extend bindings vexByte1Symbol ![value, packed] = v1)) = true := by
  change PackedSetters.Source.observations.all (fun (value, packed, e0, e1, v0, v1) =>
    decide (PackedSetters.evexByte0 value packed = e0 ∧ PackedSetters.evexByte1 value packed = e1 ∧
      PackedSetters.vexByte0 value packed = v0 ∧ PackedSetters.vexByte1 value packed = v1)) = true
  decide +kernel

example : PackedSetters.Source.installObservations.all (fun (value, packed, width, low, expected) =>
    decide (Object.partInstallWidthLow value packed width low = expected)) = true := by decide +kernel

example : [PackedSetters.evexByte0Name, PackedSetters.evexByte1Name, PackedSetters.vexByte0Name,
    PackedSetters.vexByte1Name].all (fun name =>
    (fixedBinding ⟨"ACL2", name.symbol⟩ 2).isNone && (fixedBinding name 1).isNone &&
      (remaining.arity name).isNone) = true := by decide

example : (fixedBinding ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩ 4).isNone = true := rfl

example (bindings : Bindings) :
    Sib.Source.observations.all (fun (byte, address16, expected, mod, rm, fixed) =>
      decide (extend bindings sibSymbol ![byte, address16] = expected ∧
        Sib.modField byte = mod ∧ Sib.rmField byte = rm ∧ Sib.fixByte byte = fixed)) = true := by
  change Sib.Source.observations.all (fun (byte, address16, expected, mod, rm, fixed) =>
    decide (Sib.predicate byte address16 = expected ∧
      Sib.modField byte = mod ∧ Sib.rmField byte = rm ∧ Sib.fixByte byte = fixed)) = true
  decide +kernel

example : (fixedBinding ⟨"ACL2", "X86-DECODE-SIB-P"⟩ 2).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "X86-DECODE-SIB-P$INLINE"⟩ 2).isNone = true := rfl
example : (fixedBinding Sib.predicateName 1).isNone = true := rfl
example : remaining.arity Sib.predicateName = none := by decide

example (bindings : Bindings) : Status.observations.all (fun o =>
    decide (extend bindings faultSymbol (fun _ => o.state) = o.fault ∧
      extend bindings msSymbol (fun _ => o.state) = o.ms)) = true := rfl

example : (fixedBinding ⟨"ACL2", "APP-VIEW"⟩ 1).isNone = true := rfl
example : (fixedBinding Status.appViewName 2).isNone = true := rfl
example : remaining.arity ⟨"X86ISA", "APP-VIEW"⟩ = none := by decide

example (bindings : Bindings) :
    extend bindings appViewSymbol (fun _ => .nil) = Object.truth := rfl

example (bindings : Bindings) :
    extend bindings appViewSymbol (fun _ => .nil) ≠ X86Schema.Source.appViewRead .nil := by
  change Object.truth ≠ Object.nil
  decide

example (bindings : Bindings) :
    X86Schema.AppView.Source.readSamples.all (fun (_, state, _, result) =>
      decide (extend bindings appViewSymbol (fun _ => state) = result)) = true := by
  change X86Schema.AppView.Source.readSamples.all (fun (_, state, _, result) =>
    decide (Status.appView state = result)) = true
  decide +kernel

private def ripSymbol : X86Step.frontier.Symbol 1 := ⟨Status.Rip.readName, by decide⟩

example : (fixedBinding ⟨"ACL2", "RIP"⟩ 1).isNone = true := rfl
example : (fixedBinding ⟨"X86ISA", "RIP$A"⟩ 1).isNone = true := rfl
example : (fixedBinding Status.Rip.readName 2).isNone = true := rfl
example : remaining.arity Status.Rip.readName = none := by decide

example (bindings : Bindings) : Status.Rip.Source.readObservations.all (fun (state, result) =>
    decide (extend bindings ripSymbol (fun _ => state) = result)) = true := by
  change Status.Rip.Source.readObservations.all (fun (state, result) =>
    decide (Status.Rip.read state = result)) = true
  decide +kernel

example : Status.Rip.Source.fixObservations.all (fun (value, fixed, readBack) =>
    decide (Status.Rip.fix value = fixed ∧ fixed = readBack)) = true := by decide +kernel

example : [enablePeripheralsName, handleExceptionsName].all (fun name =>
    (fixedBinding ⟨"ACL2", name.symbol⟩ 1).isNone &&
    (fixedBinding name 2).isNone && (remaining.arity name).isNone) = true := by decide

example (bindings : Bindings) :
    Source.observations.all (fun (state, enable, handle) =>
      decide (extend bindings enableSymbol (fun _ => state) = enable ∧
        extend bindings exceptionsSymbol (fun _ => state) = handle)) = true := by
  change Source.observations.all (fun (state, enable, handle) =>
    decide (enablePeripherals state = enable ∧ handleExceptions state = handle)) = true
  decide +kernel

example : (fixedBinding ⟨"ACL2", inhibitInterruptsName.symbol⟩ 1).isNone = true := rfl
example : (fixedBinding inhibitInterruptsName 2).isNone = true := rfl
example : remaining.arity inhibitInterruptsName = none := by decide
example : remaining.arity Status.InhibitWriter.writeName = none := by decide
example : (fixedBinding Status.InhibitWriter.writeName 1).isNone = true := rfl
example : (fixedBinding ⟨"ACL2", Status.InhibitWriter.writeName.symbol⟩ 2).isNone = true := rfl

private def inhibitWriterSymbol : X86Step.frontier.Symbol 2 := ⟨Status.InhibitWriter.writeName, by decide⟩

example (bindings : Bindings) :
    Status.InhibitWriter.Source.observations.all (fun (value, state, result) =>
      decide (extend bindings inhibitWriterSymbol ![value, state] = result)) = true := by
  change Status.InhibitWriter.Source.observations.all (fun (value, state, result) =>
    decide (Status.InhibitWriter.write value state = result)) = true
  decide +kernel

example (bindings : Bindings) :
    Source.inhibitObservations.all (fun (state, result) =>
      decide (extend bindings inhibitSymbol (fun _ => state) = result)) = true := by
  change Source.inhibitObservations.all (fun (state, result) =>
    decide (inhibitInterrupts state = result)) = true
  decide +kernel

example : Status.setEntries Status.AppView.primitives .nil .nil .nil (.integer 3) = .integer 3 := rfl

example : Status.setEntries Status.AppView.primitives .nil .nil .truth (.integer 3) =
    .cons (.cons .nil .truth) (.integer 3) := rfl

example (bindings : Bindings) (index values : Object) :
    extend bindings mvNthSymbol ![index, values] = index.mvNth values := rfl
example (bindings : Bindings) (x y : Object) :
    extend bindings eqlSymbol ![x, y] = x.eql y := rfl
example (bindings : Bindings) (x : Object) :
    extend bindings notSymbol (fun _ => x) = x.logicalNot := rfl

example : (fixedBinding ⟨"ACL2", "FAULT"⟩ 1).isNone = true := rfl
example : (fixedBinding faultName 2).isNone = true := rfl
example : (fixedBinding ⟨"ACL2", "X86-EXEC-PERIPHERALS"⟩ 1).isNone = true := rfl
example : (fixedBinding Status.Peripherals.name 2).isNone = true := rfl
example : remaining.arity Status.Peripherals.name = none := by decide
example : remaining.arity Status.MsWriter.writeName = none := by decide
example : (fixedBinding Status.MsWriter.writeName 1).isNone = true := rfl
example : (fixedBinding ⟨"ACL2", "!MS"⟩ 2).isNone = true := rfl

private def msWriterSymbol : X86Step.frontier.Symbol 2 := ⟨Status.MsWriter.writeName, by decide⟩

example (bindings : Bindings) :
    Status.MsWriter.Source.observations.all (fun (value, state, result) =>
      decide (extend bindings msWriterSymbol ![value, state] = result)) = true := by
  change Status.MsWriter.Source.observations.all (fun (value, state, result) =>
    decide (Status.MsWriter.write value state = result)) = true
  decide +kernel
example : remaining.arity partSelectLowHighName = none := by decide
example : (fixedBinding ⟨"ACL2", "PART-SELECT-LOW-HIGH$INLINE"⟩ 3).isNone = true := rfl
example : (fixedBinding ⟨"BITOPS", "PART-SELECT-LOW-HIGH"⟩ 3).isNone = true := rfl
example : (fixedBinding partSelectLowHighName 2).isNone = true := rfl

example (bindings : Bindings) : FixedWidth.Source.observations.all (fun (x, _, adr, num, nxt) =>
    decide (extend bindings prefixesAdrSymbol (fun _ => x) = adr ∧
      extend bindings prefixesNumSymbol (fun _ => x) = num ∧
      extend bindings prefixesNxtSymbol (fun _ => x) = nxt)) = true := by
  change FixedWidth.Source.observations.all (fun (x, _, adr, num, nxt) =>
    decide (x.prefixesAdr = adr ∧ x.prefixesNum = num ∧ x.prefixesNxt = nxt)) = true
  decide +kernel

example : [prefixesAdrName, prefixesNumName, prefixesNxtName].all (fun name =>
    (fixedBinding ⟨"ACL2", name.symbol⟩ 1).isNone && (fixedBinding name 2).isNone) = true := by decide

example : ["PREFIXES->ADR", "PREFIXES->NUM", "PREFIXES->NXT"].all (fun name =>
    (fixedBinding ⟨"X86ISA", name⟩ 1).isNone) = true := by decide

-- Transitive helpers are internal to the checked readers.
example : [(⟨"X86ISA", "PREFIXES-FIX$INLINE"⟩, 1), (⟨"ACL2", "LOGHEAD$INLINE"⟩, 2),
    (⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩, 3)].all (fun (name, arity) =>
    (X86Step.frontier.arity name).isNone && (fixedBinding name arity).isNone) = true := by decide

private def both := (Status.observations[1]'(by decide)).state
private def msOnly := (Status.observations[2]'(by decide)).state

example (bindings : Bindings) : (machineBindings bindings).run (.integer 2) both = both :=
  (machineBindings bindings).fault_exit _ _ (by intro h; contradiction)

example (bindings : Bindings) : (machineBindings bindings).run (.integer 2) msOnly = msOnly :=
  (machineBindings bindings).ms_exit _ _ rfl (by intro h; contradiction)

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``fixedBinding, ``extend, ``machineBindings, ``installed_exact, ``remaining_entries_exact,
    ``remaining_exact, ``remaining_iff, ``remaining_count, ``remaining_delta,
    ``extend_of_fixed, ``extend_of_remaining, ``fault_agrees, ``ms_agrees, ``appView_agrees, ``enablePeripherals_agrees, ``handleExceptions_agrees, ``inhibitInterrupts_agrees, ``inhibitWriter_agrees, ``msWriter_agrees,
    ``partSelectLowHigh_agrees, ``prefixesAdr_agrees, ``prefixesNum_agrees, ``prefixesNxt_agrees, ``rip_agrees,
    ``sib_agrees, ``evexByte0_agrees, ``evexByte1_agrees, ``vexByte0_agrees, ``vexByte1_agrees,
    ``selectAddressSize_agrees, ``operationMode_agrees, ``readIp_agrees, ``addIp_agrees, ``opcodeModrm_agrees,
    ``peripherals_agrees, ``step_defining_equation, ``run_equation_holds, ``halted_holds]
  let reader := #[
    ``Status.appView,
    ``Status.persistentRead,
    ``Status.AppView.interpretation,
    ``Status.AppView.appView_equation,
    ``Status.AppView.appViewA_equation,
    ``Status.AppView.xr_equation,
    ``Status.AppView.get_equation,
    ``Status.AppView.get1_equation,
    ``Status.AppView.toMtr_equation,
    ``Status.AppView.recP_equation,
    ``Status.AppView.recP1_equation,
    ``Status.AppView.appView_identity,
    ``Status.AppView.elemDefault_equation,
    ``Status.AppView.elemP_equation,
    ``Status.AppView.elemDefaultTop_equation,
    ``Status.AppView.elemPTop_equation,
    ``Status.AppView.boolFix_equation,
    ``Status.AppView.ttyBufferP_equation,
    ``Status.AppView.endp_equation,
    ``Status.AppView.before_equation]
  let booleanReaders := #[``enablePeripherals, ``handleExceptions,
    ``enablePeripherals_equation, ``enablePeripheralsA_equation,
    ``handleExceptions_equation, ``handleExceptionsA_equation, ``defaults_of_not_recordP, ``fixCase_equation]
  let update := #[``inhibitInterrupts, ``inhibitInterrupts_equation,
    ``inhibitInterruptsA_equation, ``inhibitInterrupts_of_not_recordP,
    ``Status.setEntries, ``Status.RecordUpdate.setEntries_equation]
  let writer := #[``Status.InhibitWriter.write, ``Status.InhibitWriter.fix_selected,
    ``Status.InhibitWriter.fixTop_equation, ``Status.InhibitWriter.setRecord_equation,
    ``Status.InhibitWriter.setEntries_equation, ``Status.InhibitWriter.xw_equation, ``Status.InhibitWriter.writeA_equation_of_fix,
    ``Status.InhibitWriter.writeA_equation, ``Status.InhibitWriter.write_equation,
    ``Status.InhibitWriter.write_nil_of_rejected]
  let msWriter := #[``Status.MsWriter.write, ``Status.MsWriter.fixCase_equation, ``Status.MsWriter.selectedFix_equation,
    ``Status.MsWriter.writeA_equation_of_fix, ``Status.MsWriter.writeA_equation,
    ``Status.MsWriter.write_equation, ``Status.MsWriter.write_nil_of_rejected]
  let rip := #[``Status.Rip.read, ``Status.Rip.read_equation, ``Status.Rip.readA_equation,
    ``Status.Rip.read_of_rejected, ``Status.Rip.accepts_iff, ``Status.Rip.fix,
    ``Status.Rip.ifix_equation, ``Status.Rip.logapp_equation, ``Status.Rip.logext_equation,
    ``Status.Rip.fix_equation, ``Status.Rip.fix_of_noninteger]
  let sib := #[``Sib.predicate, ``Sib.predicate_equation, ``Sib.fixByte_equation,
    ``Sib.modField_equation, ``Sib.rmField_equation, ``Sib.predicate_eq_truth_iff]
  let packed := #[``PackedSetters.evexByte0, ``PackedSetters.evexByte1, ``PackedSetters.vexByte0,
    ``PackedSetters.vexByte1, ``PackedSetters.evexByte0_equation, ``PackedSetters.evexByte1_equation,
    ``PackedSetters.vexByte0_equation, ``PackedSetters.vexByte1_equation, ``PackedSetters.byteFix_equation,
    ``PackedSetters.evexFix_equation, ``PackedSetters.vexFix_equation, ``PackedSetters.partInstall_equation,
    ``PackedSetters.logmask_equation, ``PackedSetters.ifix_equation, ``PackedSetters.nfix_equation,
    ``Object.logmask_eq, ``Object.partInstallWidthLow_testBit, ``Object.fixedWidthUpdate_testBit]
  let addressSize := #[``AddressSize.select, ``AddressSize.select_equation, ``AddressSize.select_cases,
    ``AddressSize.select_of_rejected, ``AddressSize.segmentAttribute_equation,
    ``AddressSize.segmentAttributeA_equation, ``AddressSize.segmentAttribute_of_rejected,
    ``AddressSize.descriptorD_equation, ``AddressSize.descriptorFix_equation,
    ``AddressSize.descriptorD_of_noninteger, ``AddressSize.numericEqual_equation]
  let operationMode := #[``OperationMode.mode, ``OperationMode.mode64, ``OperationMode.mode_equation,
    ``OperationMode.mode64_equation, ``OperationMode.mode_cases, ``OperationMode.mode_of_rejected,
    ``OperationMode.msr, ``OperationMode.msr_equation, ``OperationMode.msrA_equation,
    ``OperationMode.msr_of_rejected, ``OperationMode.n12_equation, ``OperationMode.descriptorL_equation,
    ``OperationMode.eferFix_equation, ``OperationMode.eferLma_equation]
  let readIp := #[``ReadIp.read, ``ReadIp.read_equation, ``ReadIp.read_cases, ``ReadIp.read_of_rejected,
    ``ReadIp.n16_equation, ``ReadIp.n32_equation, ``ReadIp.n16_mod, ``ReadIp.n32_mod]
  let addIp := #[``Translated.Literal.value?, ``AddIp.add, ``AddIp.add_equation, ``AddIp.add_result_list,
    ``AddIp.segmentLimit_equation, ``AddIp.segmentLimitA_equation, ``AddIp.segmentLimit_of_rejected,
    ``AddIp.integerRange_equation, ``AddIp.zip_equation, ``AddIp.fix_equation, ``AddIp.exptAtTwo_equation,
    ``AddIp.signedByte48_equation, ``AddIp.canonical_equation, ``AddIp.canonical_eq_truth_iff]
  let opcodeModrm := #[``OpcodeModrm.query, ``OpcodeModrm.query_equation, ``OpcodeModrm.query_of_missing,
    ``OpcodeModrm.missingOpcode_truthy, ``OpcodeModrm.mode64_equation, ``OpcodeModrm.mode32_equation,
    ``OpcodeModrm.aref1_equation, ``OpcodeModrm.default_equation, ``OpcodeModrm.header_equation,
    ``OpcodeModrm.assocEqual_equation, ``OpcodeModrm.assocKeyword_equation, ``OpcodeModrm.eq_equation,
    ``OpcodeModrm.null_equation, ``OpcodeModrm.not_equation, ``OpcodeModrm.endp_equation, ``OpcodeModrm.atom_equation]
  let audited := declarations ++ reader ++ booleanReaders ++ update ++ writer ++ msWriter ++ rip ++
    sib ++ packed ++ addressSize ++ operationMode ++ readIp ++ addIp ++ opcodeModrm
  for declaration in audited do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 X86-RUN reduced frontier: audited {audited.size} declarations"

end Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests

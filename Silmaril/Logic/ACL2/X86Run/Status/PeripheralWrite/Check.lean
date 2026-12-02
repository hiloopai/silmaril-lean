module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Source
public import Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite

open Standard Translated

def selectedFix (key value : Object) : Object :=
  if key = memKey then fixByte value else Timestamp.selectedFix key value

def operationsWithFix (fix : Object → Object → Object) : List (Name × AppView.Operation) :=
  [(Source.write64Name, ⟨3, fun args => write64 (args 0) (args 1) (args 2)⟩),
   (Source.write32Name, ⟨3, fun args => write32 (args 0) (args 1) (args 2)⟩),
   (Source.byteName, ⟨3, fun args => byte (args 0) (args 1) (args 2)⟩),
   (Source.byteAName, ⟨3, fun args => byte (args 0) (args 1) (args 2)⟩),
   (Source.selectName, ⟨3, fun args => (args 0).partSelectWidthLow (args 1) (args 2)⟩),
   AppView.unary Source.ifixName Object.ifix,
   AppView.binary ⟨"ACL2", "LOGTAIL$INLINE"⟩ Object.logtail] ++
    Timestamp.counterOperations ++ InhibitWriter.operations fix

def operations : List (Name × AppView.Operation) := operationsWithFix selectedFix

def eval (scope : List Name) (body : Raw)
    (h : (lower (AppView.signatureOf operations) scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower (AppView.signatureOf operations) scope body).get h).eval
    (AppView.interpretationOf operations) args

/-- Open calls in the clock/TTY suffix of the actual translated definition. -/
structure ClockTTY where
  writeFault : Object → Object → Object
  writeClock : Object → Object → Object
  readClock : Object → Object
  readByte : Object → Object → Object
  readTTY : Object → Object
  readFlags : Object → Object
  interruptFlag : Object → Object
  writeTTY : Object → Object → Object

def remainingOperations (rest : ClockTTY) : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"X86ISA", "!FAULT"⟩ rest.writeFault,
   AppView.binary ⟨"X86ISA", "!LAST-CLOCK-EVENT"⟩ rest.writeClock,
   AppView.unary ⟨"X86ISA", "LAST-CLOCK-EVENT"⟩ rest.readClock,
   AppView.binary ⟨"X86ISA", "MEMI"⟩ rest.readByte,
   AppView.unary ⟨"X86ISA", "READ-TTY"⟩ rest.readTTY,
   AppView.unary ⟨"X86ISA", "RFLAGS"⟩ rest.readFlags,
   AppView.unary ⟨"X86ISA", "RFLAGSBITS->INTF$INLINE"⟩ rest.interruptFlag,
   AppView.binary ⟨"X86ISA", "WRITE-TTY"⟩ rest.writeTTY]

def peripheralOperations (rest : ClockTTY) : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "FAULT"⟩ (fault.read AppView.primitives),
   AppView.binary ⟨"ACL2", "MV-NTH"⟩ Object.mvNth] ++ operations ++ remainingOperations rest

theorem peripherals_lowers (rest : ClockTTY) :
    (lower (AppView.signatureOf (peripheralOperations rest))
      Source.peripheralsFormals Source.peripherals).isSome = true := by rfl

def evalPeripherals (rest : ClockTTY) (state : Object) : Object :=
  ((lower (AppView.signatureOf (peripheralOperations rest))
      Source.peripheralsFormals Source.peripherals).get (peripherals_lowers rest)).eval
    (AppView.interpretationOf (peripheralOperations rest)) (fun _ => state)

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite

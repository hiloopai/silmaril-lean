module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Source
public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock

open Standard Translated

def selectedFix (key value : Object) : Object :=
  if key = countKey then value.nfix
  else if key = fault.field then value
  else PeripheralWrite.selectedFix key value

def operations : List (Name × AppView.Operation) :=
  [AppView.unary Source.readCountName readCount,
   AppView.unary Source.readCountAName readCount,
   AppView.binary Source.writeCountName writeCount,
   AppView.binary Source.writeCountAName writeCount,
   AppView.unary Source.readFlagsName readFlags,
   AppView.unary Source.readFlagsAName readFlags,
   AppView.binary Source.readByteName readByte,
   AppView.binary Source.readByteAName readByte,
   AppView.binary Source.writeFaultName writeFault,
   AppView.binary Source.writeFaultAName writeFault,
   AppView.unary Source.interruptFlagName interruptFlag,
   AppView.unary Source.fixFlagsName fixFlags,
   AppView.unary ⟨"X86ISA", "FAULT"⟩ readFault] ++
    PeripheralWrite.operationsWithFix selectedFix

def eval (scope : List Name) (body : Raw)
    (h : (lower (AppView.signatureOf operations) scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower (AppView.signatureOf operations) scope body).get h).eval
    (AppView.interpretationOf operations) args

/-- The only still supplied declarations in the full peripheral interpretation. -/
structure TTY where
  read : Object → Object
  write : Object → Object → Object

def clockTTY (tty : TTY) : PeripheralWrite.ClockTTY :=
  ⟨writeFault, writeCount, readCount, readByte, tty.read, readFlags, interruptFlag, tty.write⟩

def evalPeripherals (tty : TTY) (state : Object) : Object :=
  PeripheralWrite.evalPeripherals (clockTTY tty) state

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock

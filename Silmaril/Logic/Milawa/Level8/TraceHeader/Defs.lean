module

public import Silmaril.Logic.Milawa.Level8.Hypbox.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8

/-- The fields read from an already decoded trace by a parent constructor. -/
structure TraceHeader where
  box : Hypbox
  lhs : Term
  rhs : Term
  iffp : Bool
  deriving DecidableEq, Repr

def TraceHeader.formula (trace : TraceHeader) : Formula :=
  under trace.box.formula (relation trace.iffp trace.lhs trace.rhs)

def TraceHeader.atbl (trace : TraceHeader) (ctx : Context) : Bool :=
  trace.box.atbl ctx && termAtbl ctx trace.lhs && termAtbl ctx trace.rhs

end Silmaril.Milawa.Level8

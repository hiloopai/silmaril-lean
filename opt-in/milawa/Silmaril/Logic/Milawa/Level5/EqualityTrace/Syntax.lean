module

public import Silmaril.Logic.Milawa.Staged.Defs

public section

namespace Silmaril.Milawa.Level5.Eqtrace

inductive Kind where
  | primary | secondary | directIff | negativeIff
  | weakening | trans1 | trans2 | trans3
  deriving DecidableEq

def Kind.read : String → Option Kind
  | "PRIMARY" => some .primary
  | "SECONDARY" => some .secondary
  | "DIRECT-IFF" => some .directIff
  | "NEGATIVE-IFF" => some .negativeIff
  | "WEAKENING" => some .weakening
  | "TRANS1" => some .trans1
  | "TRANS2" => some .trans2
  | "TRANS3" => some .trans3
  | _ => none

structure Endpoints where
  lhs : Term
  rhs : Term
  iffMode : Bool

/-- Source composite guards count the cons spine. The leaf recognizers compare
against a constructed trace with a NIL tail, so retain that shape separately. -/
inductive Trace where
  | node (kind : Kind) (ends : Endpoints) (children : List Trace) (proper : Bool)

def Trace.ends : Trace → Endpoints
  | .node _ ends _ _ => ends

structure Hypbox where
  left : List Term
  right : List Term

def variant : String → Option Bool
  | "RW.EQTRACE-BLDR" => some false
  | "RW.EQTRACE-CONTRADICTION-BLDR" => some true
  | _ => none

end Silmaril.Milawa.Level5.Eqtrace

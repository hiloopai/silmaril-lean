module

public import Silmaril.Logic.Milawa.Level1.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8

def nilTerm : Term := .quote .nil

def truthTerm : Term := .quote .truth

def literal (term : Term) : Formula := .pnot (.pequal term nilTerm)

def binary (name : String) (a b : Term) : Term := .call name (.cons a (.cons b .nil))

def relation (iffp : Bool) (a b : Term) : Formula :=
  .pequal (binary (if iffp then "IFF" else "EQUAL") a b) truthTerm

def clause : List Term → Option Formula
  | [] => none
  | head :: tail => some (Level1.disjoin (literal head) (tail.map literal))

/-- The two proper term lists in the source hypbox pair. -/
structure Hypbox where
  left : List Term
  right : List Term
  deriving DecidableEq, Repr

def Hypbox.formula (box : Hypbox) : Option Formula :=
  match clause box.left, clause box.right with
  | some left, some right => some (.por left right)
  | some left, none => some left
  | none, right => right

def termAtbl (ctx : Context) (term : Term) : Bool :=
  term.wellFormed ctx.hasArity (fun _ => true)

def Hypbox.atbl (box : Hypbox) (ctx : Context) : Bool :=
  box.left.all (termAtbl ctx) && box.right.all (termAtbl ctx)

def under (common : Option Formula) (f : Formula) : Formula :=
  match common with
  | none => f
  | some p => .por p f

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

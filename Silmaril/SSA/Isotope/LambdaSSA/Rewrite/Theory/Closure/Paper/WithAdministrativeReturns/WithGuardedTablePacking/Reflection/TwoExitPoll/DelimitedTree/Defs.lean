module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Defs

/-! # Finite visible trees with delimited feedback -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DelimitedTree

open Paper.WithAdministrativeReturns.BitFragment.Recursive (Code Normal)
open Paper.WithCaseBind.BitQuery (signature Trace Event request queryBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)

/-- Interior requests always use label false. A leaf selects feedback
at zero or an outward position at one or two. Requests and leaves all
use the latest Bit, so no hidden slot choice has to be recovered. -/
inductive Tree where
  | ret (label : Fin 3)
  | ask (left right : Tree)

def Tree.normal (t : Tree) (n : Nat) : Normal 3 (n + 1) :=
  match t with
  | .ret label => .ret label 0
  | .ask l r => .ask false 0 (l.normal (n + 1)) (r.normal (n + 1))

def Tree.hasExit : Tree → Bool
  | .ret label => decide (label ≠ 0)
  | .ask l r => l.hasExit || r.hasExit

/-- A marked request exposes the current header state in the query field. -/
def decode (e : Event) : Option Bool :=
  if e.label then some e.query else none

/-- Execute one request before selecting its continuation. -/
def requestThen {A : Type} (label : Bool) (l r : Bool → Trace A) (g : Bool) : Trace A :=
  request label (bit g) >>= fun
    | .inl x => l (queryBit x)
    | .inr x => r (queryBit x)

def leaf (out : Fin 3) (x : Bool) : Result ⊕ Bool :=
  if out = 0 then .inr x else .inl (out.val - 1, encodeBit (bit x))

def Tree.run : Tree → Bool → Trace (Result ⊕ Bool)
  | .ret out => fun g => pure (leaf out g)
  | .ask l r => requestThen false l.run r.run

/-- The first request uses the reserved marker true. The exit
certificate gives terminating access at either header Bit. -/
structure Body where
  left : Tree
  right : Tree
  hasExit : (left.hasExit || right.hasExit) = true

def Body.normal (a : Body) : Normal 3 2 :=
  .ask true 0 (a.left.normal 2) (a.right.normal 2)

def Body.canonical (a : Body) : Region signature.Instr :=
  cfg a.normal.region

def Body.round (a : Body) : Bool → Trace (Result ⊕ Bool) :=
  requestThen true a.left.run a.right.run

/-- Read one round of events to its ordered label and final Bit. -/
abbrev Parser := Bool → List Event → Option (Fin 3 × Bool)

def followAsk (label : Bool) (l r : Parser) (g : Bool) : List Event → Option (Fin 3 × Bool)
  | [] => none
  | e :: rest => if e.label = label ∧ e.query = g then
      (if e.right then r else l) e.payload rest
    else none

def Tree.follow : Tree → Parser
  | .ret out => fun g w => if w.isEmpty then some (out, g) else none
  | .ask l r => followAsk false l.follow r.follow

def Body.follow (a : Body) : Parser :=
  followAsk true a.left.follow a.right.follow

/-- Independent typed source spelling with a checked one-step normal form. -/
structure Spelling (a : Body) where
  body : Code 3 2
  normalizes : body.normalize id = a.normal

def Spelling.written {a : Body} (p : Spelling a) : Region signature.Instr :=
  cfg (p.body.region id)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DelimitedTree

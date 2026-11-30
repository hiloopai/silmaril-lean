module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Defs

/-! # Cyclic polling with a visible dispatch request in every round -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.ReplyDispatch

open Paper.WithAdministrativeReturns.BitFragment.Recursive (Code Normal)
open Paper.WithCaseBind.BitQuery (signature Trace request queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)

/-- Query the current state, then choose a poll protocol by the reply tag.
The selected protocol queries the actual reply payload. On a backedge the
whole dispatch request runs again with the new state. -/
structure Schedule where
  dispatch : Bool
  left : Poll
  right : Poll

def Schedule.select (a : Schedule) (right : Bool) : Poll :=
  if right then a.right else a.left

def Schedule.normal (a : Schedule) : Normal 3 2 :=
  .ask a.dispatch 0 (a.left.normalAt 2) (a.right.normalAt 2)

def Schedule.canonical (a : Schedule) : Region signature.Instr :=
  cfg a.normal.region

def Schedule.round (a : Schedule) (state : Bool) : Trace (Result ⊕ Bool) :=
  request a.dispatch (bit state) >>= fun
    | .inl x => a.left.round (queryBit x)
    | .inr x => a.right.round (queryBit x)

def Schedule.dispatchWord (a : Schedule) (g tag payload : Bool) : Word :=
  FreeMonoid.of (event a.dispatch g (tag, payload))

def Schedule.acceptWord (a : Schedule) (g tag x mid out payload : Bool) : Word :=
  let p := a.select tag
  a.dispatchWord g tag x *
    (FreeMonoid.of (event p.first x (!p.repeatRight, mid)) *
      FreeMonoid.of (event p.second mid (out, payload)))

def Schedule.repeatWord (a : Schedule) (g tag x next : Bool) : Word :=
  let p := a.select tag
  a.dispatchWord g tag x * FreeMonoid.of (event p.first x (p.repeatRight, next))

/-- The certificate refers to the full one-step shape, including both uses
of the feedback label and both ordered outward exits in each dispatch arm. -/
structure Spelling (a : Schedule) where
  body : Code 3 2
  normalizes : body.normalize id = a.normal

def Spelling.written {a : Schedule} (p : Spelling a) : Region signature.Instr :=
  cfg (p.body.region id)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.ReplyDispatch

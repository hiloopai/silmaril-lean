module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Defs
public import Silmaril.Logic.Milawa.World.Defs

@[expose] public section

namespace Silmaril.Milawa.ClauseRewrite.Live

open Level8 (truthTerm nilTerm Hypbox)
open Level8.EqTrace (Tree Method negative? termLess contradictionGuard)

def orderedSeed (method : Method) (iffp : Bool) (lhs rhs : Term) : Option Tree :=
  if termLess lhs rhs then some (.node method ⟨lhs, rhs, iffp⟩ [])
  else if termLess rhs lhs then some (.node method ⟨rhs, lhs, iffp⟩ [])
  else none

def directSeed (method : Method) (iffp : Bool) (name : String) (guts : Option Term) : Option Tree := do
  let .call symbol (.cons lhs (.cons rhs .nil)) ← guts | none
  if symbol == name then orderedSeed method iffp lhs rhs else none

/-- The four initial traces of RW.EQDATABASE-EXTEND, in source order. -/
def assumptionSeeds (world : World) (nhyp : Term) : List Tree :=
  let guts := (negative? nhyp).map Prod.snd
  [if world.assmPrimaryp then directSeed .primary false "EQUAL" guts else none,
    if world.assmSecondaryp then orderedSeed .secondary false nilTerm nhyp else none,
    if world.assmDirectp then directSeed .directIff true "IFF" guts else none,
    if world.assmNegativep then guts.bind (fun term =>
      match term with
      | .quote value => if value == .nil then orderedSeed .negativeIff true truthTerm term else none
      | _ => orderedSeed .negativeIff true truthTerm term) else none].filterMap id

/-- From the empty database, skip extensions with no seeds. A first
singleton contradictory seed is the only trace in its new eqset and is
retained by later extensions. All other nonempty updates leave this scope. -/
def initialContradiction (world : World) : List Term → Option (Option Tree)
  | [] => some none
  | nhyp :: rest =>
    match assumptionSeeds world nhyp with
    | [] => initialContradiction world rest
    | [candidate] => if contradictionGuard candidate.ends then some (some candidate) else none
    | _ => none

/-- ASSUME-LEFT-LIST and ASSUME-RIGHT-LIST extend tail first and keep the
input lists as the left and right hypbox snapshots. -/
def assumptionContradiction (world : World) (box : Hypbox) : Option (Option Tree) :=
  initialContradiction world (box.left.reverse ++ box.right.reverse)

end Silmaril.Milawa.ClauseRewrite.Live

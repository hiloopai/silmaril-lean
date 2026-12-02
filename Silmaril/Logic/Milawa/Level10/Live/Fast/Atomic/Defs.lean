module

public import Silmaril.Logic.Milawa.Level10.Live.Fast.Defs

/-! The variable and constant arms of pinned Milawa's fast clause rewriter,
starting from the image of a computed assumption database. -/

@[expose] public section

namespace Silmaril.Milawa.Level10.Live.Fast.Atomic

open ClauseRewrite.Live (Assumptions Control Eqset)
open Level8 (Hypbox)
open Level8.EqTrace (termLess)

/-- The data used by RW.FAST-EQSET-LOOKUP. -/
structure FastEqset where
  head : Term
  tail : List Term

def FastEqset.ofSlow (row : Eqset) : FastEqset :=
  ⟨row.head, row.tail.map (·.ends.rhs)⟩

def FastEqset.lookup (row : FastEqset) (term : Term) : Option Term :=
  if termLess term row.head then none
  else if row.tail.contains term then some row.head else none

/-- In a source EQSET every spoke has the representative as its LHS. -/
def coherent (row : Eqset) : Bool :=
  row.tail.all (fun spoke => spoke.ends.lhs == row.head)

def lookup (rows : List FastEqset) (term : Term) : Option Term :=
  rows.findSome? (·.lookup term)

inductive Step where
  | contradiction
  | rewrite (rhs : Term) (forced : List Formula)
  deriving DecidableEq

def Step.ofEvidence : Level8.StepEvidence → Step
  | .contradiction _ => .contradiction
  | .rewrite trace => .rewrite trace.header.rhs trace.forced

/-- The independent constant arm needs only depth and the canonical
quoted result. The variable arm reads RHS membership in the ordered fast
row image. Both have an empty force vector. -/
def rewrite (ctrl : Control) (assms : Assumptions) (term : Term) (iffp : Bool) : Option Step :=
  match term with
  | .var _ =>
    let rows := if iffp then assms.database.iffsets else assms.database.equalsets
    if rows.all coherent then return .rewrite ((lookup (rows.map FastEqset.ofSlow) term).getD term) []
    else none
  | .quote value =>
    return .rewrite (if ctrl.world.depth == 0 then term else Level8.Ground.resultTerm iffp value) []
  | _ => none

/-- Start at the typed assumption image boundary. The slow builder still
computes the database from the todo and done lists. -/
def takeStep (ctrl : Control) (term : Term) (box : Hypbox) : Option Step := do
  let assms ← Assumptions.fromBox ctrl.world box
  if assms.database.contradiction.isSome then return .contradiction
  else rewrite ctrl assms term true

/-- RW.FAST-CREWRITE-CLAUSE-AUX over the implemented fast steps.
Non-atomic steps without a contradiction report the boundary as failure. -/
def sweep (ctrl : Control) : List Term → List Term → List Formula → Option Summary
  | [], done, forces => some ⟨false, done, forces⟩
  | term :: todo, done, forces => do
    match ← takeStep ctrl term ⟨todo, done⟩ with
    | .contradiction => return ⟨true, [], forces⟩
    | .rewrite rhs forced =>
      let forces := forced ++ forces
      if Level8.obvious rhs then return ⟨true, [], forces⟩
      else sweep ctrl todo (rhs :: done) forces

end Silmaril.Milawa.Level10.Live.Fast.Atomic

module

public import Silmaril.Logic.Milawa.Level8.Defs

@[expose] public section

namespace Silmaril.Milawa.ClauseRewrite.Live

open Level8 (truthTerm nilTerm Hypbox Trace)
open Level8.EqTrace (Tree Method Leaf leafFor negative? termLess contradictionGuard)

/-- The four inputs to one source EQDATABASE-EXTEND, in source order. -/
def assumptionSeeds (world : World) (nhyp : Term) : List Tree :=
  let seed := fun enabled method =>
    if enabled then (leafFor method nhyp).map (fun leaf => Tree.node method leaf.ends []) else none
  [seed world.assmPrimaryp .primary, seed world.assmSecondaryp .secondary,
    seed world.assmDirectp .directIff, seed world.assmNegativep .negativeIff].filterMap id

def eqTrans1 (mode : Bool) (first second : Tree) : Tree :=
  .node .trans1 ⟨first.ends.lhs, second.ends.rhs, mode⟩ [first, second]

def eqTrans3 (mode : Bool) (first second : Tree) : Tree :=
  .node .trans3 ⟨first.ends.lhs, second.ends.lhs, mode⟩ [first, second]

def eqWeaken (trace : Tree) : Tree :=
  .node .weakening { trace.ends with iffp := true } [trace]

structure Eqset where
  head : Term
  iffp : Bool
  tail : List Tree
  deriving Repr

/-- RW.EQSET-LOOKUP checks the order cutoff and then searches the RHS list.
A representative is relevant even though it has no lookup trace. -/
def Eqset.lookup (set : Eqset) (term : Term) : Option Tree :=
  if termLess term set.head then none else set.tail.find? (fun trace => trace.ends.rhs == term)

def Eqset.relevant (set : Eqset) (term : Term) : Bool :=
  set.head == term || (set.lookup term).isSome

def Eqset.updateTail (set : Eqset) (bridge : Tree) : List Tree :=
  set.tail.map (eqTrans1 bridge.ends.iffp bridge)

def Eqset.extend (set : Eqset) (trace : Tree) : Eqset :=
  let ends := trace.ends
  if ends.lhs == set.head then
    if (set.lookup ends.rhs).isSome then set else ⟨set.head, ends.iffp, trace :: set.tail⟩
  else if ends.rhs == set.head then
    ⟨ends.lhs, ends.iffp, trace :: set.updateTail trace⟩
  else
    match set.lookup ends.lhs, set.lookup ends.rhs with
    | some _, some _ => set
    | some left, none => ⟨set.head, ends.iffp, eqTrans1 ends.iffp left trace :: set.tail⟩
    | none, some right =>
      if termLess set.head ends.lhs then
        ⟨set.head, ends.iffp, eqTrans3 ends.iffp right trace :: set.tail⟩
      else
        let bridge := eqTrans3 ends.iffp trace right
        ⟨ends.lhs, ends.iffp, bridge :: set.updateTail bridge⟩
    | none, none => set

/-- RW.JOIN-EQSETS transports the bridge through each row's representative.
The smaller-left arm reverses the left tail. The smaller-right arm reverses
the transported left tail. The bridge is a child of those transported traces. -/
def Eqset.join (left right : Eqset) (trace : Tree) : Option Eqset := do
  let ends := trace.ends
  let leftBridge ← if ends.lhs == left.head then some trace
    else (left.lookup ends.lhs).map (fun spoke => eqTrans1 ends.iffp spoke trace)
  if termLess left.head right.head then
    let bridge ← if ends.rhs == right.head then some leftBridge
      else (right.lookup ends.rhs).map (eqTrans3 ends.iffp leftBridge)
    return ⟨left.head, ends.iffp, left.tail.reverse ++ right.updateTail bridge⟩
  else if termLess right.head left.head then
    let rightSpoke ← right.lookup ends.rhs
    let bridge := eqTrans3 ends.iffp rightSpoke leftBridge
    return ⟨right.head, ends.iffp, (left.updateTail bridge).reverse ++ right.tail⟩
  else none

/-- Source guards make representatives unique within each relation table.
Removing by representative therefore removes the selected row exactly. -/
def extendEqsets (rows : List Eqset) (trace : Tree) : Option (List Eqset) := do
  let ends := trace.ends
  let left := rows.find? (·.relevant ends.lhs)
  let right := rows.find? (·.relevant ends.rhs)
  match left, right with
  | none, none => return ⟨ends.lhs, ends.iffp, [trace]⟩ :: rows
  | some selected, none | none, some selected =>
    return selected.extend trace :: rows.filter (·.head != selected.head)
  | some l, some r =>
    if l.head == r.head then return rows
    let joined ← l.join r trace
    return joined :: rows.filter (fun row => row.head != l.head && row.head != r.head)

structure Eqdatabase where
  equalsets : List Eqset := []
  iffsets : List Eqset := []
  contradiction : Option Tree := none
  deriving Repr

def firstContradiction (rows : List Eqset) : Option Tree :=
  rows.findSome? (fun row => row.tail.find? (fun trace => contradictionGuard trace.ends))

/-- Insert the equal seeds into EQUAL, propagate their weakenings when IFF
tracking is on, then insert the direct and negative IFF seeds. Preserve
any prior contradiction and search EQUAL rows before IFF rows. -/
def Eqdatabase.extend (database : Eqdatabase) (world : World) (nhyp : Term) : Option Eqdatabase := do
  let seeds := assumptionSeeds world nhyp
  if seeds.isEmpty then return database
  let equals := seeds.filter (fun trace => !trace.ends.iffp)
  let iffs := seeds.filter (·.ends.iffp)
  let lifted := if world.assmDirectp || world.assmNegativep then equals.map eqWeaken else []
  let equalsets ← equals.foldlM extendEqsets database.equalsets
  let iffsets ← (lifted ++ iffs).foldlM extendEqsets database.iffsets
  let contradiction := database.contradiction.orElse fun _ =>
    (firstContradiction equalsets).orElse fun _ => firstContradiction iffsets
  return ⟨equalsets, iffsets, contradiction⟩

/-- RW.TRY-EQUIV-DATABASE selects one relation table and the first matching
RHS trace. An EQUAL lookup is never substituted for an IFF table lookup. -/
def Eqdatabase.tryEquiv (database : Eqdatabase) (term : Term) (iffp : Bool) : Option Tree :=
  let rows := if iffp then database.iffsets else database.equalsets
  rows.findSome? (·.lookup term)

def smartNegate (term : Term) : Term :=
  ((negative? term).map Prod.snd).getD (Level8.notTerm term)

/-- The source uses the first row relevant to quoted NIL (which need not
be its head) and smart-negates every RHS in row order. -/
def Eqdatabase.trueTerms (database : Eqdatabase) : List Term :=
  match database.equalsets.find? (·.relevant nilTerm) with
  | none => []
  | some row => row.tail.map (fun trace => smartNegate trace.ends.rhs)

structure Assumptions where
  box : Hypbox
  database : Eqdatabase := {}
  deriving Repr

def Assumptions.fromBox (world : World) (box : Hypbox) : Option Assumptions := do
  let database ← (box.left.reverse ++ box.right.reverse).foldlM (fun db term => db.extend world term) {}
  return ⟨box, database⟩

/-- RW.ASSUME-LEFT extends the current database in place in source order.
Rebuilding from the augmented box would put the new hypothesis before the
right assumptions and could select a different representative trace. -/
def Assumptions.assumeLeft (assms : Assumptions) (world : World) (term : Term) : Option Assumptions := do
  let database ← assms.database.extend world term
  return ⟨Level8.RewriteIf.prepend term assms.box, database⟩

def Assumptions.trace (assms : Assumptions) (term : Term) (iffp : Bool) : Option Trace := do
  let ordered ← assms.database.tryEquiv term iffp
  return .assumptions ⟨assms.box, term, ordered.ends.lhs, iffp⟩ ordered

end Silmaril.Milawa.ClauseRewrite.Live

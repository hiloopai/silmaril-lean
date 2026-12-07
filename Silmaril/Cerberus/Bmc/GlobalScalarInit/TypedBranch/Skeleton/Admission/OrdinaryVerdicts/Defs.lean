module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Rows.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts

open Cat
open GuardBinding.Semantics.Decision (wireName)

abbrev V := Fin Branch.Rows

/-- Only assigned endpoint observations supply a rank. A vertex outside the
live edge support need not have any observed clock. -/
def Readouts.rank (v : Readouts) (a : V) : Option Int :=
  (v.rows.filter (·.key == "sb_rf")).findSome? fun r =>
    (if r.source == a.val then r.leftClock else none).orElse fun _ =>
      if r.target == a.val then r.rightClock else none

def strictEdge (rank : V → Option Int) (a b : V) : Bool :=
  ((do
    let x ← rank a
    let y ← rank b
    return decide (x < y)) : Option Bool) == some true

def sbRf (r : HbProjection.Readouts) (q : CohProjection.Comparison) : Matrix Branch.Rows :=
  fun a b => q.env.active a && q.env.active b && (r.matrix "sb" a b || q.env.rel .rf a b)

def checkRank (m : Matrix Branch.Rows) (rank : V → Option Int) : Bool :=
  (vertices Branch.Rows).all fun a => (vertices Branch.Rows).all fun b => !m a b || strictEdge rank a b

def emptyScFence {n : Nat} (η : Env n) : Bool :=
  (vertices n).all fun a => !η.active a || (!η.set .sc a && !η.set .f a)

def observedScFenceEmpty (t : Table) (η : Env Branch.Rows) : Bool :=
  (vertices Branch.Rows).all fun a => !η.active a ||
    ((match t.get (wireName "etype!161") (eventVec a.val) with
      | some (.eventType .load) | some (.eventType .store) => true
      | _ => false) && t.lookup (wireName "memord!160") (eventVec a.val) == some .na)

/-- Compare the observed pre-completion operands to their same-checkpoint
values on the guarded support. PSC is deliberately confined to this no-SC,
no-fence cut; the shape checker does not accept a general PSC compiler. -/
def checkValues (c : CatSource.Capture) (t : Table) (r : HbProjection.Readouts)
    (q : CohProjection.Comparison) (v : Readouts) : Bool := Id.run do
  let some eco := EcoProjection.readMatrix c t "eco" | return false
  let some fr := EcoProjection.readMatrix c t "fr" | return false
  let some mo := EcoProjection.readMatrix c t "mo" | return false
  let vs := vertices Branch.Rows
  return checkRank (sbRf r q) v.rank && (emptyScFence q.env && observedScFenceEmpty t q.env) &&
    vs.all fun a => vs.all fun b =>
      let live := sbRf r q a b
      let diag := a == b
      let values k : Bool := (v.find k a.val b.val).any fun x =>
        x.truth && (match k with
        | "coh" => !x.firstBit && q.roots a && !CohProjection.bad q.env q.hb q.eco a
        | "atomic1" => x.firstBit == (q.env.active a && eco a a) && !x.firstBit
        | "atomic2" => x.firstBit == (q.env.active a &&
            vs.any (fun j => q.env.active j && fr a j && mo j a)) && !x.firstBit
        | "psc" | "psc_base" | "psc_f" => !x.firstBit && x.secondBit == some false
        | "sc" => !x.firstBit
        | "sb_rf" => x.firstBit == live && (!live ||
            (x.leftClock == v.rank a && x.rightClock == v.rank b))
        | _ => false)
      ( !diag || diagonals.all values) && (equations ++ orders).all values

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

/-- Restore the old CAT index by restriction only: the query, solver ordinals,
admission table and strict HB observations are otherwise unchanged. -/
def check (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (r : HbProjection.Readouts)
    (v : Readouts) : Bool :=
  checkRows c en it v && CohProjection.check l (catView c) (enumeratorView en) it s i t r &&
  (CohProjection.prepare (catView c) i.graph t r).any (fun q => checkValues (catView c) t r q v)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts

module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.EcoProjection.Defs
public import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection

open Cat (Env Matrix SimpleExpr vertices)
open GuardBinding.Semantics.Decision (wireName)

abbrev V := Fin Branch.Rows

def hbEnumerator (c : CatSource.Capture) (en : Enumerator.Capture) : Enumerator.Capture :=
  let rows := (CatSource.EcoRows.hbView c).entries
  let cat := en.memory.cat.filter fun r =>
    rows.any fun e => (e.key,e.fromAid,e.toAid) == (r.key,r.fromAid,r.toAid)
  {en with memory := {en.memory with cat}}

def relation (g : Projected.Execution) (role name : String) : Option (Matrix Branch.Rows) := do
  let r ← g.relation role (wireName name)
  if !Projected.relationCheck g r then none else
  return fun a b => (r.cells.find? (fun c => c.ends == (a.val,b.val))).any (·.bit)

/-- Source environment for this non-atomic scalar sample, with the builtin RF
and CO maps as observed, not replacement primitives from a local witness.
Other primitives are immaterial to the selected source bindings and constraint. -/
def environment (c : CatSource.Capture) (g : Projected.Execution) (t : Table)
    (r : HbProjection.Readouts) : Option (Env Branch.Rows) := do
  if !Projected.checkExecution g then none else
  let rf ← EcoProjection.readMatrix c t "rf-map"
  let co ← EcoProjection.readMatrix c t "co-map"
  let po ← relation g "core" "po"
  let asw ← relation g "core" "asw"
  let loc ← relation g "extra" "same_loc"
  let set := fun s (a : V) => (g.source a.val).any fun x => match s with
    | .r => x.read | .w => !x.read | .i => a.val == 0 | .na => true | _ => false
  return ⟨r.active, (·.val != 0), set, fun k => match k with
    | .rf => rf | .co => co | .po => po | .asw => asw | .loc => loc | _ => fun _ _ => false⟩

structure Comparison where
  env : Env Branch.Rows
  hb : Matrix Branch.Rows
  eco : Matrix Branch.Rows
  sourceHb : Matrix Branch.Rows
  sourceEco : Matrix Branch.Rows
  roots : V → Bool

def prepare (c : CatSource.Capture) (g : Projected.Execution) (t : Table)
    (r : HbProjection.Readouts) : Option Comparison := do
  let η ← environment c g t r
  let eco ← EcoProjection.readMatrix c t "eco"
  let bs ← (Cat.Cached.evalBindings η Cat.RC11.program).toOption
  let h ← bs.lookup (.ordinary "hb")
  let e ← bs.lookup (.ordinary "eco")
  let bits ← (vertices Branch.Rows).mapM fun a => do
    let row ← c.find "coh" a.val a.val
    let .bool b ← strict t c.rf.ast row.term | none
    some b
  return ⟨η, r.hb, eco, h, e, fun a => bits[a.val]? == some true⟩

def expression (h e : Matrix Branch.Rows) : SimpleExpr (Matrix Branch.Rows) := .seq (.ref h) (.ref e)

def bad (η : Env Branch.Rows) (h e : Matrix Branch.Rows) : V → Bool := fun a =>
  ((expression h e).eval η id).guard η.active a a

def Comparison.check (q : Comparison) : Bool :=
  let vs := vertices Branch.Rows
  (vs.all fun a => vs.all fun b => !(q.env.active a && q.env.active b) ||
    (q.hb a b == q.sourceHb a b && q.eco a b == q.sourceEco a b)) &&
  (vs.all fun a => q.roots a && q.roots a == !(bad q.env q.hb q.eco a))

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

/-- Re-use the HB verifier on a restriction of the very same enumerator CAT
index. Solver slots, iteration, ground observations and admission slice are
unchanged. The full enumerator join is also required by the ECO check. -/
def check (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (r : HbProjection.Readouts) : Bool :=
  EcoProjection.check l c en it s i &&
  HbProjection.check l (CatSource.EcoRows.hbView c) (hbEnumerator c en) it s i t r id &&
  (prepare c i.graph t r).any Comparison.check

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection

module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.EcoRows.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.EcoProjection

open Cat (Env Matrix vertices)
open GuardBinding.Semantics.Decision (wireName)

private def bit (c : CatSource.Capture) (t : Table) (key : String) (a b : Nat) : Option Bool := do
  let term ← CatSource.EcoRows.lhs c key a b
  let .bool b ← strict t c.rf.ast term | none
  some b

private def root (c : CatSource.Capture) (e : Enumerator.Capture) (it : Enumerator.Iteration) (s : Slice)
    (t : Table) (x : CatSource.Entry) : Bool :=
  x.slots.any fun (g,q) =>
    (e.memory.cat.find? (fun y => y.key == x.key && y.fromAid == x.fromAid && y.toAid == x.toAid)).any fun y =>
      (y.generic,y.withinMemory) == (g,q) && it.beforeBlock[y.ordinal]? == some y.root &&
      (atSlot s y.ordinal).any fun z => z.role == "memory" && z.within == q &&
        SameTerm s c.rf.ast z.term x.term && strict t c.rf.ast x.term == some (.bool true)

private def readMatrix (c : CatSource.Capture) (t : Table) (key : String) : Option (Matrix Branch.Rows) := do
  let vs := vertices Branch.Rows
  let rows ← vs.mapM fun a => vs.mapM fun b => bit c t key a b
  return fun a b => (rows[a.val]?.bind (·[b.val]?)) == some true

private def compare (c : CatSource.Capture) (t : Table) : Option Bool := do
  let vs := vertices Branch.Rows
  let guards ← vs.mapM fun a => do
    let .bool v ← t.get (wireName "guard!162") (eventVec a.val) | none
    some v
  let active := fun (i : Fin Branch.Rows) => guards[i.val]? == some true
  let rf ← readMatrix c t "rf-map"
  let co ← readMatrix c t "co-map"
  let classes (s : Cat.BaseSet) (i : Fin Branch.Rows) :=
    (c.rf.ast.rows.find? (·.aid == i.val)).any fun row =>
      match s with | .r => row.read | .w => !row.read | _ => false
  let η : Env Branch.Rows := ⟨active, fun _ => false, classes,
    fun p => match p with | .rf => rf | .co => co | _ => fun _ _ => false⟩
  -- Evaluate only the three source bindings, in dependency order; no earlier
  -- named binding is an input of this slice.
  let names := ["mo", "fr", "eco"]
  let base : Cat.Name → Matrix Branch.Rows := fun _ _ _ => false
  let (_,ok) ← names.foldlM (fun (ρ,ok) name => do
    let name' := Cat.Name.ordinary name
    let decl ← Cat.RC11.program.bindings.find? (·.name == name')
    let computed := decl.body.evalBinding η ρ
    let actual ← readMatrix c t name
    let same := vs.all fun a => vs.all fun b => computed a b == actual a b
    return ((fun n => if n == name' then computed else ρ n), ok && same)) (base,true)
  return ok

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

/-- The `mo`, `fr` and `eco` rows compared with the pinned CAT bindings on
one active cut with the strictly read builtin relations as inputs. This is
not identification of those primitive inputs with a separate local witness. -/
def check (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (e : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) : Bool :=
  ((do
    let t ← Admission.check s e it i
    return CatSource.EcoRows.check l c && Enumerator.check e && Enumerator.agreesCat e c &&
      e.iterations[it.ordinal]? == some it && Projected.agreesSource i.graph c &&
      Projected.agreesIteration i.graph e it &&
      c.entries.all (fun x => !(["mo","fr","eco","coh"].contains x.key) || root c e it s t x) &&
      compare c t == some true) : Option Bool) == some true

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.EcoProjection

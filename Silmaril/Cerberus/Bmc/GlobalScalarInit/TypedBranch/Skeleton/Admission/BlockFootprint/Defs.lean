module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Defs
public import Silmaril.Cerberus.Bmc.GenericExtraction.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.BlockFootprint

open Preexec PreexecCat ExactRf.Semantics
open GuardBinding.Semantics.Decision (wireName)

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}

/-- Read the two specified integers, active clocks and read selectors from
one table, transporting event IDs through the checked occurrence bindings. -/
def decode (k : Certificate tc o first u es) (t : Table) :
    Option (Branch.ReadValues × WitnessSmt.Choices Branch.Rows) := do
  let read (r : Read) : Option Int := do
    let .loadedInt (.specified z) ← t.get (wireName (readValueName r)) [] | none
    return z
  let v : Branch.ReadValues := ⟨← read 0, ← read 1⟩
  let oldId (a : Fin Branch.Rows) := ((idMap k.bindings).find? (·.2 == actionId k.shape.preexec a)).map Prod.fst
  let rf ← (List.ofFn (n := Branch.Rows) fun a => do
    if (Branch.Row.ofIndex a).form.kind.isRead then
      let .event src ← t.get (wireName "rf_inv!155") (eventVec (← oldId a)) | none
      (Cat.vertices Branch.Rows).find? fun b => oldId b == some src
    else some a).mapM id
  let clk ← (List.ofFn (n := Branch.Rows) fun a => do
    let uid ← oldId a
    let .bool active ← t.get (wireName "guard!162") (eventVec uid) | none
    if active != (k.shape.fixed 0 v).active a then none
    else if active then
      let .int z ← t.get (wireName "co_clk!153") (eventVec uid) | none
      some z
    else some 0).mapM id
  return (v, ⟨fun a => rf[a.val]?.getD a, fun a => clk[a.val]?.getD 0⟩)

def keys (fp : GenericExtraction.BlockingFootprint) : List (String × ActionId × ActionId) :=
  fp.guardTrue.map (fun i => ("guard", i, i)) ++
  fp.rfTrue.map (fun (a,b) => ("rf", a, b)) ++ fp.coTrue.map (fun (a,b) => ("co", a, b))

def transported (k : Certificate tc o first u es) (g : Projected.Execution) :
    Option (List (String × ActionId × ActionId)) :=
  g.literals.mapM fun l => do
    let ids := idMap k.bindings
    return (l.role, ← ids.lookup l.source, ← ids.lookup l.target)

def leanFootprint (k : Certificate tc o first u es) (v : Branch.ReadValues)
    (w : WitnessSmt.Choices Branch.Rows) : GenericExtraction.BlockingFootprint :=
  GenericExtraction.footprint k.shape.preexec v (k.shape.candidate 0 v w) false

/-- The admitted table evaluates both roots, while the extractor's checked
literal inventory is exactly the generic Lean footprint up to permutation. -/
structure Checked (k : Certificate tc o first u es) (t : Table) (e : Enumerator.Capture)
    (it : Enumerator.Iteration) (g : Projected.Execution) where
  joined : Enumerator.check e = true ∧ e.iterations.contains it = true ∧
    Projected.checkExecution g = true ∧ Projected.agreesIteration g e it = true ∧
    Projected.agreesSkeleton g u = true
  values : Branch.ReadValues
  choices : WitnessSmt.Choices Branch.Rows
  decoded : decode k t = some (values, choices)
  inventory : ∃ ks, transported k g = some ks ∧ ks.Perm (keys (leanFootprint k values choices))
  positive : strict t e.ast it.blockInput.term = some (.bool true)
  negative : strict t e.ast it.blocker.term = some (.bool false)

/-- Attach independently checked portable roots to the same iteration and
compare their factors with the Lean footprint after renaming by typed path.
This checks the supplied table `t`; it does not establish that `t` came from
`Admission.check` or from an upstream solver execution. -/
def check (k : Certificate tc o first u es) (t : Table) (e : Enumerator.Capture)
    (it : Enumerator.Iteration) (g : Projected.Execution) : Option (Checked k t e it g) :=
  if hj : Enumerator.check e = true ∧ e.iterations.contains it = true ∧
      Projected.checkExecution g = true ∧ Projected.agreesIteration g e it = true ∧
      Projected.agreesSkeleton g u = true then
    match hd : decode k t, hk : transported k g with
    | some (v,w), some ks =>
      if h : ks.Perm (keys (leanFootprint k v w)) ∧
          strict t e.ast it.blockInput.term = some (.bool true) ∧
          strict t e.ast it.blocker.term = some (.bool false) then
        some ⟨hj,v,w,hd,⟨ks,hk,h.1⟩,h.2.1,h.2.2⟩
      else none
    | _, _ => none
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.BlockFootprint

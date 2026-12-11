module

import Silmaril.Logic.Lem.Numeric.Source.Meaning.Read
meta import Silmaril.Logic.Lem.Numeric.Source.Meaning.Read
import Silmaril.Logic.Lem.Numeric.Source.Meaning.Calls
meta import Silmaril.Logic.Lem.Numeric.Source.Meaning.Calls
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Composing vector and family forms without comparing their children -/

namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Tests
open Reconstruction.Expression
open Elaboration (Sources Component Job)

private def files : Sources := [("base.lem", "
module N = struct
  val first [`head`] : forall 'a ''w. ''w >= 1 => vector 'a ''w -> 'a
  let first v = v.[0]
  let copy = first
end"), ("use.lem", "
import Base module Q = Base.N
val x : bool let x = [|false;Q.head [|true;false|]|].[1]
val y : bool let y = [|false;Q.copy [|true;false|]|].[1]")]

private def mixed (target : Surface.Target) : Option (List Bool) := do
  let .ok d := Standard.linkSources target files | none
  let b := d.development
  let w := b.world
  let p := d.prepared
  let _ := Vector.types p.types
  let i := cast (congrArg (Component (Numeric.Adapter.rules target p.types) p.rules) p.vectors.symm) p.numericPart
  let o := Numeric.Adapter.operations i b.files.extension.rules_eq (b.files.extension.types_eq.trans p.vectors.symm)
  let combine := fun ns => (Vectors.proposer (ps := []) o.vec.hom).sum (Instances.proposer w ns)
  let some linked := Read.definition? b ["Use","x"] ⟨[], .bool⟩ _ _ (fun ns => (combine ns).step) 32 | none
  let direct : Handler (Forms.sum (Closed []) (Instances (Instances.present w.frame) linked.ns []))
      (Site.Value Fin.elim0) := Handler.sum (Vectors.value (ps := []) p.types Fin.elim0)
    (Instances.value (ps := []) (ns := linked.ns) (Instances.interpretation (w := w.frame) (w.runtimeAt o.types)) Fin.elim0)
  let result : Bool := linked.result.tree.denote (w.runtimeAt o.types) Fin.elim0 direct (fun i => i.elim0)
  let saved ← w.bodyAt ["Use","x"]
  if h : saved.scheme = ⟨0, .bool⟩ then
    let body : Elaboration.Body w.frag ⟨0, .bool⟩ := h ▸ saved.term
    let read := fun (x : String) (sizes : Instances.Sizes w) => do
      let (ns, rhs) ← b.files.jobs.findSome? fun job =>
        match job with
        | Job.definition k ns _ rhs => if k == ["Use", x] then some (ns, rhs) else none
        | _ => none
      let proposer := (Vectors.proposer (ps := []) o.vec.hom).sum (Instances.proposer w ns sizes)
      return (Read.read w ns _ _ proposer.step 32 [] Fin.elim0 rhs.val body).isSome
    return [result, ← read "y" (Instances.inferSizes w),
      ← read "x" (fun _ _ _ => some (fun _ => 1)), ← read "x" (fun _ _ _ => some (fun _ => 0))]
  else none

#guard mixed .hol == some [true, false, false, false]
#guard mixed .isabelle == some [true, false, false, false]

-- Identical erased arrows still denote different symbols.
private abbrev phantom : Scheme 0 1 := ⟨[], .bool⟩
private def slot (n : Nat) : phantom.Instance ⟨0, .bool⟩ :=
  .mk (fun _ => n) (by simp [Satisfies])

example : (phantom.symbolEq _ (slot 0) (slot 1)).isNone := by decide +kernel

run_cmd do
  for n in [``Scheme.symbolEq_iff, ``Instances.proposer, ``Instances.inclusion_eq] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Tests

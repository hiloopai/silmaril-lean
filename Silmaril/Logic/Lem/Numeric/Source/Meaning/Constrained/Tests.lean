module

import Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Read
meta import Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Read
import Silmaril.Logic.Lem.Numeric.Source.Meaning.Standard
meta import Silmaril.Logic.Lem.Numeric.Source.Meaning.Standard
meta import Lean.Util.CollectAxioms

/-! # Equal erased carriers with different numeric call dictionaries -/

namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Tests
open Reconstruction.Expression
open Elaboration (Sources)
private def files : Sources := [("family.lem", "
class (Tag 'a) val tag : 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end
instance (Tag bool) let tag x = x end
val first [`which`] : forall 'a ''w. Tag 'a; ''w >= 1 => vector 'a ''w -> bool
let first v = tag v.[0]"),
("use.lem", "open import Family
val flat : bool let flat = which [|(true,false,true)|]
val nest : bool let nest = first [|(true,(false,true))|]
val bit : bool let bit = Family.which ([|false;true|].[1 .. 2])")]

private def trial (t : Surface.Target) : Option (List Bool) := do
  let .ok d := Standard.linkSources t files | none
  let b := d.development
  let w := b.world
  let i := Adapter.Constrained.site d.prepared.classes d.prepared.qualifiedPart (w := w) b.files.extension.rules_eq
  let g := Read.Mixed.standard d
  let prop := fun ns => (proposer (ps:=[]) i ns).sum (Vectors.proposer (Read.Mixed.embed g))
  let sig : Elaboration.Signature := ⟨[], .bool⟩
  let fetch := fun x => Read.definition? b ["Use",x] sig _ _ (fun ns => (prop ns).step) 16
  let read := fun (x : String) => do
    let some r := fetch x | none
    let _ := Vector.types d.prepared.types
    let M := w.runtimeAt g.vectors.types
    let direct : Handler (Forms.sum (Form i r.ns []) (Closed [])) (Site.Value Fin.elim0) :=
      Handler.sum (meaning (ps := []) (i := i) (ns := r.ns) M Fin.elim0) (Vectors.value (ps := []) d.prepared.types Fin.elim0)
    return (r.result.tree.denote M Fin.elim0 direct (fun j => j.elim0) : Bool)
  let some flat := fetch "flat" | none
  let some nest := fetch "nest" | none
  let term := flat.value.saved flat.available
  let changed := (Read.read w nest.ns _ _ (prop nest.ns).step 16 [] Fin.elim0 nest.rhs.val term).isSome
  return [← read "flat", ← read "nest", ← read "bit", changed]

#guard trial .hol == some [true, false, true, false]
#guard trial .isabelle == some [true, false, true, false]

run_cmd do
  for n in [``Call.evidence_unique, ``licensed, ``realizes, ``proposer] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Tests

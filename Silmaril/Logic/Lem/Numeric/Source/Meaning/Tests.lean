module

import Silmaril.Logic.Lem.Numeric.Source.Meaning.Read
meta import Silmaril.Logic.Lem.Numeric.Source.Meaning.Read
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Reading original vector syntax against saved standard definitions -/

namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Tests
open Reconstruction.Expression
open Elaboration (Sources Job Component)

private def source : Sources := [("vec.lem", "
  let second = [|false;true|].[1]
  let first = [|false;true|].[0]
  let swapped = [|true;false|].[1]
  let cut = [|true;false|].[2 .. 2]
  val empty : vector bool 0 let empty = [||]
  val pick : vector bool 2 -> bool let pick v = v.[0]
  let both = ([|false;true|].[1 .. 2]).[0]"),
  ("use.lem", "import Vec let y = Vec.first")]

private def inspect (target : Surface.Target) : Option (List Bool) := do
  let .ok d := Standard.linkSources target source | none
  let b := d.development
  let w := b.world
  let p := d.prepared
  letI := Vector.types p.types
  let hd := b.files.extension.types_eq.trans p.vectors.symm
  let i := cast (congrArg (Component (Numeric.Adapter.rules target p.types) p.rules) p.vectors.symm) p.numericPart
  let o := Numeric.Adapter.operations i b.files.extension.rules_eq hd
  let read := fun (x y : String) (a : Core.Ty 0) => do
    let (ns, rhs) ← b.files.jobs.findSome? fun job =>
      match job with
      | Job.definition k ns _ rhs => if k == ["Vec", x] then some (ns, rhs) else none
      | _ => none
    let saved ← w.bodyAt ["Vec", y]
    if h : saved.scheme = ⟨0, a⟩ then
      let body : Elaboration.Body w.frag ⟨0, a⟩ := h ▸ saved.term
      return (Read.read w ns (ps := []) _ _ (Vectors.proposer o.vec.hom).step 32 [] Fin.elim0 rhs.val body).isSome
    else none
  return [← read "second" "second" .bool, ← read "first" "second" .bool, ← read "swapped" "second" .bool,
    ← read "both" "both" .bool, ← read "cut" "cut" (Vector.vec .bool 0),
    ← read "empty" "empty" (Vector.vec .bool 0), ← read "pick" "pick" (.arr (Vector.vec .bool 2) .bool)]

#guard inspect .hol == some [true, false, false, true, true, true, true]
#guard inspect .isabelle == some [true, false, false, true, true, true, true]

-- The standalone numeric basis owns its bit literals. Standard routes
-- them through its scalar profile, whose symbols are intentionally distinct.
private abbrev rules := Numeric.Adapter.rules .hol .unit
private abbrev w := Elaboration.World.start rules (Vector.types .unit)
private def embed : Core.Hom Vector.fragment w.frag := fun _ x => .inr ⟨x, rfl⟩

private def bit (written supplied : Bool) :=
  (Read.read w Source.initial (ps := []) _ _ (Vectors.proposer embed).step 1 [] Fin.elim0
    (.lit (.bit written)) ((Vector.bitLit supplied).map embed)).isSome

example : bit true true ∧ bit true false = false := by decide +kernel

run_cmd do
  for n in [``Vector.symbolEq_iff, ``Vectors.licensed, ``Vectors.realizes, ``Vectors.installed, ``Vectors.proposer] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Tests

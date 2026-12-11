module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals.Tests
open Elaboration Core
open scoped Shallow

private def raw := lem_files% ["num.lem" =>
  "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
   instance (Numeral bool) let fromNumeral n = true end
   val yes : bool
   let yes = 17"]

private abbrev D := Library.Scalar.types .unit
private abbrev target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private abbrev scal (isa : Bool) := Library.Adapter.rules (target isa) .unit
private abbrev cls (isa : Bool) := Classes.Adapter.rules (target isa)
private abbrev rules (isa : Bool) := (scal isa).union (cls isa) rfl
private abbrev lhs (isa : Bool) : Component (scal isa) (rules isa) D := Component.left (a := scal isa) (b := cls isa) rfl
private abbrev rhs (isa : Bool) : Component (cls isa) (rules isa) D := Component.right (a := scal isa) (b := cls isa) rfl
private def hooks (isa : Bool) :=
  let base := ((Library.Adapter.adapter (target isa) .unit).combine (Classes.Adapter.adapter (target isa) D) rfl).hooks
  (Classes.Adapter.numerals (rhs isa) (lhs isa) rfl).orElse base

private def linked (isa : Bool) := raw.link (rules isa) D (hooks isa) (by cases isa <;> lem_rfl)
private abbrev dev (isa : Bool) := (linked isa).development
private abbrev bit : Elaboration.Signature := ⟨[], .bool⟩
private def lib (isa : Bool) :=
  includeThrough ((lhs isa).includes (dev isa).files.extension.rules_eq (dev isa).files.extension.types_eq)
    (Library.Adapter.ownBasis (target isa) .unit)

private def context (isa : Bool) (ns : Namespace) :=
  (Classes.Adapter.inventory ((rhs isa).readNotes (dev isa).files.extension.rules_eq) ns).context

private def get? (isa : Bool) :=
  definition? (dev isa) ["Num", "yes"] bit (X := fun ns => Form (lib isa) (context isa ns) ns [])
    (fun _ => code) (fun _ => ready) (fun ns => (proposer (lib isa) (context isa ns) ns 4).step) 4

private def yes (isa : Bool) := (get? isa).get (by cases isa <;> lem_rfl)

example (isa : Bool) : (yes isa).value.apply Fin.elim0 = true := by cases isa <;> lem_rfl

private abbrev model (isa : Bool) := (dev isa).world.runtimeAt (dev isa).files.extension.types_eq

example (isa : Bool) :
    letI := D
    (yes isa).result.tree.denote (model isa) Fin.elim0 (meaning (ps := []) (lib := lib isa) (model isa) Fin.elim0) (fun i => i.elim0) = true :=
  let hr := (dev isa).files.extension.rules_eq
  let ops := Mixed.constructorsAt _ (dev isa).files.extension.types_eq hr
  ((yes isa).denotes Fin.elim0 _ ops.1 ops.2 (realizes (by rw [hr]; rfl) _)).symm.trans (by cases isa <;> lem_rfl)

-- Replace the installed factory by a local constant function at the
-- very same type. The result is still true, but the head is wrong.
private def substituted (isa : Bool) :=
  let u := yes isa
  let fn : Term (dev isa).world.frag Fin.elim0 (.arr Library.Scalar.numeral (.bool : Ty 0)) := .lam (.bool true)
  let t := Library.Adapter.applyNumeral (lib isa) fn 17
  (proposer (lib isa) (context isa u.ns) u.ns (ps := []) 4 ⟨[], Fin.elim0, u.rhs.val, .bool⟩ t).isSome

example (isa : Bool) : substituted isa = false := by cases isa <;> lem_rfl

private def sources {ss} (_ : Shallow.Parsed ss) := ss

private def trial (t : Surface.Target) : Option (List Bool) := do
  let ss := sources raw ++ [("client.lem", "open import Num
    val top : char let top = #'\\255'
    val empty : unit let empty = ()
    val text : string let text = \"é\"
    val mixed : list bool let mixed = [0x11; 0b10001; 17]
    val high : bit let high = #1")]
  let .ok d := Standard.linkSources t ss | none
  let some x := Combined.public? d ["Num","yes"] bit | none
  let some c := Combined.public? d ["Client","top"] ⟨[], Library.Scalar.char⟩ | none
  let some m := Combined.public? d ["Client","mixed"] ⟨[], .list .bool⟩ | none
  let changed := Combined.reader d [] x.ns 16 [] Fin.elim0 (.lit (.num "18" 18)) (x.value.saved x.available)
  let overflow := Combined.reader d [] c.ns 16 [] Fin.elim0 (.lit (.char "" 511)) (c.value.saved c.available)
  let vals : List Bool := m.value.apply Fin.elim0
  return [(Combined.public? d ["Client","empty"] ⟨[], Library.Scalar.unit⟩).isSome,
    (Combined.public? d ["Client","text"] ⟨[], Library.Scalar.string⟩).isSome,
    (Combined.public? d ["Client","high"] ⟨[], Library.Scalar.bit⟩).isSome,
    vals == [true, true, true], changed.isSome, overflow.isSome]

#guard trial .hol == some [true, true, true, true, false, false]
#guard trial .isabelle == some [true, true, true, true, false, false]

run_cmd do
  for n in [``proposer, ``Selects.unique, ``converted_eq, ``licensed, ``realizes_model, ``realizes, ``yes] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals.Tests

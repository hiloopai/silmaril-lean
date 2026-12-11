module

import all Silmaril.Logic.Lem.Pattern.Partial.Exps
import all Silmaril.Logic.Lem.Pattern.Partial.Pats3
meta import Silmaril.Logic.Lem.Pattern.Partial.Exps
meta import Silmaril.Logic.Lem.Pattern.Partial.Pats3
import Silmaril.Logic.Lem.Resolution.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Defs
meta import Lean.Util.CollectAxioms

/-! # Exact readback of the original Exps and Pats3 local lets -/

namespace Silmaril.Logic.Lem.Pattern.Source.Guard.Tests
open Core Elaboration Reconstruction.Expression.Read
open scoped Shallow

private def ctor (isa : Bool) :=
  Combined.public? (Partial.Exps.strict isa) ["Exps","test67a"] ⟨[],.nat⟩ 16
private def singleton (isa : Bool) :=
  Combined.public? (Partial.Pats3.strict isa) ["Pats3","test33"] ⟨[],.nat⟩ 16

set_option maxRecDepth 48000
set_option Elab.async false

#guard [false,true].all fun b => (ctor b).isSome && (singleton b).isSome

-- Every certificate for these public names has the indicated direct meaning.
private theorem two (isa : Bool) (u : Combined.Certificate (Partial.Exps.strict isa)
    ["Exps","test67a"] ⟨[],.nat⟩) : Combined.denote u Fin.elim0 = (2 : Nat) :=
  (Combined.denotes u _).symm.trans ((u.value.apply_eq (Partial.Exps.letRef isa)
    (u.value.resolves.unique (Partial.Exps.letRef isa).resolves) _).trans (Partial.Exps.just_value isa))

private theorem four (isa : Bool) (u : Combined.Certificate (Partial.Pats3.strict isa)
    ["Pats3","test33"] ⟨[],.nat⟩) : Combined.denote u Fin.elim0 = (4 : Nat) :=
  (Combined.denotes u _).symm.trans ((u.value.apply_eq (Partial.Pats3.ref isa)
    (u.value.resolves.unique (Partial.Pats3.ref isa).resolves) _).trans (Partial.Pats3.value isa))

-- Kernel readback of both selectors in an open function across two files.
private def files := lem_files% [
  "tags.lem" => "type tag = Left of bool | Right of bool",
  "use.lem" => "import Tags
    val test : bool -> bool
    let test z = let Tags.Left x = Tags.Left z in let [y;w] = [false;x] in w"]

private def d (isa : Bool) := files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
private abbrev sig : Elaboration.Signature := ⟨[], .arr .bool .bool⟩

private def checked (isa : Bool) :=
  (Combined.public? (d isa) ["Use","test"] sig 16).get (by cases isa <;> lem_rfl)

private theorem identity (isa b : Bool) : Combined.denote (checked isa) Fin.elim0 b = b := by
  rw [← Combined.denotes]
  cases isa <;> lem_rfl

-- Compare with the exact saved term in the same lexical namespace.
-- A parse failure cannot count as a rejected candidate.
private def edits := lem_files% ["edits.lem" => "
let wrong z = let Tags.Left x = Tags.Right z in let [y;w] = [false;x] in w
let change z = let Tags.Left x = Tags.Left false in let [y;w] = [false;x] in w
let first z = let Tags.Left x = Tags.Left z in let [y;w] = [false;x] in y
let short z = let Tags.Left x = Tags.Left z in let [y;w] = [x] in w
let unknown z = let Tags.Left x = Tags.Left z in let [y;w] = (if x then [false;x] else []) in w
let shadow Tags = let Tags.Left x = Tags.Left Tags in let [y;w] = [false;x] in w"]

private def altered (isa : Bool) (n : Nat) : Option (List Bool) := do
  let c := checked isa
  let f ← edits.val.head?
  (f.decls.take n).mapM fun decl => do
    let .value (.plain _ b) := decl.val | none
    let (_,e) ← bindingRhs b
    return (Combined.reader (d isa) [] c.ns 16 [] Fin.elim0 e.val (c.value.saved c.available)).isSome

#guard [false,true].all fun b => altered b 6 == some [false,false,false,false,false,false]

private theorem rejects (isa : Bool) : altered isa 3 = some [false,false,false] := by
  cases isa <;> lem_rfl

-- The plain identity computes the same function but omits both selectors.
private def plain (isa : Bool) : Bool :=
  let c := checked isa
  let t : Body (d isa).development.world.frag sig.scheme := .lam (.var 0)
  (Combined.reader (d isa) [] c.ns 16 [] Fin.elim0 c.rhs.val t).isSome

private theorem exactBody (isa : Bool) : plain isa = false := by cases isa <;> lem_rfl

run_cmd do
  for n in [``licensed, ``realizesAt, ``Unary.licensed, ``Unary.realizesAt, ``Unary.Row.priority,
      ``two, ``four, ``identity, ``rejects, ``exactBody] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Pattern.Source.Guard.Tests

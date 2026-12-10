module

import Silmaril.Logic.Lem.Datatype.Adapter.Defs
import Silmaril.Logic.Lem.Numeric.Vector.Defs
import Silmaril.Logic.Lem.Core.Library.Thms
meta import Silmaril.Logic.Lem.Datatype.Adapter.Defs

/-! Standard file-linker replay at the common upstream pin. The two empty
pervasives imports and the monomorphic interpretation of numeral syntax
are fixtures. No library implementations are inferred from these names. -/

open Silmaril.Logic.Lem Core Elaboration

private def natural : Rules where
  target := .hol
  expression w _ _ _ _ e a t :=
    letI := w.types
    match e, a, t with
    | .lit (.num _ k), .nat, v => ∀ δ ρ, v.eval w.runtime δ ρ = k
    | _, _, _ => False

private def numbers (D : TypeModel) : Adapter natural D := fun _ i => {
  expression w hr _ ns ps _ ls Γ e _ := match e with
    | ⟨_, .lit (.num s k)⟩ =>
      letI := w.types
      let t := (Data.numeral (Γ := Γ) k).map w.data
      have ok : natural.expression w.frame ns ps ls Γ (.lit (.num s k)) .nat t := by
        intro δ ρ
        change t.eval w.runtime δ ρ = k
        exact (Term.eval_map ..).trans (by rw [w.dataLaw (by simp [hr])]; rfl)
      some (.ok ⟨_, Checked.adapt t hr (i.rules.2.1 _ _ _ _ _ _ _ _ ok)⟩)
    | _ => none }

private def vector : Datatype.Source.Profile := ⟨[.ty, .length], ["a"], ["n"]⟩

private def integer : TypeCtor := ⟨[], "integer", 0, 0⟩

@[instance_reducible] private def types : TypeModel :=
  ((Numeric.Vector.types .unit).bind integer (fun _ _ => ⟨Int, 0⟩)).bind
    ⟨[], "string", 0, 0⟩ (fun _ _ => ⟨String, ""⟩)

private def run (sources : Sources) : Check (Nat × List Bool × List Nat) := do
  let fs ← parseSources sources
  let builtins := Numeric.vectorHead :: integer :: scalarTypes
  let env := Datatype.Source.Env.initial.external [] "vector" vector
  (Datatype.Adapter.prepare .hol types fs builtins env).bind fun P =>
    let hooks := ((P.adapter .hol).combine (numbers P.types) rfl).hooks
    (linkFilesWith _ P.types hooks fs).bind fun b => do
      let _ := b.world.types
      let keys := ["before", "after", "first", "second", "third", "fourth"]
      let ns ← keys.mapM fun x => do
        let c ← b.exported ⟨⟨default, "Use"⟩, [⟨default, x⟩]⟩ .nat
        return (show Nat from c.term.value b.world.runtime Fin.elim0)
      return (P.families.length, b.claims.map (·.run), ns)

private def client := "
open import Record_test
import Basic_typedefs Caml_typedef
let before = u.field_two
let after = g.field_two
let first = yy.field_two
let second = zz.field_two
let third = yy_comm.field_two
let fourth = zz_comm.field_two
assert original : t.field_one
assert changed : f.field_one
assert retained : g.field_four
assert retained2 : g.field_three
assert reordered : zz_comm.field_three
let term = Basic_typedefs.C2
let ty = Caml_typedef.TC_bool
"

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected a pinned Lem source tree")
  let basic ← IO.FS.readFile (root ++ "/tests/ident_backend/basic_typedefs.lem")
  let caml ← IO.FS.readFile (root ++ "/examples/ocaml_light/caml_typedef.lem")
  let records ← IO.FS.readFile (root ++ "/tests/backends/record_test.lem")
  let lines := records.splitOn "\n"
  let recordText := String.intercalate "\n" (lines.take 11 ++ (lines.drop 14).take 15)
  let decls := String.intercalate "\n" ((caml.splitOn "\n").take 304)
  let empty := "let {ocaml} inactive = false"
  let data ← IO.ofExcept (run [("use.lem", client), ("basic_typedefs.lem", basic),
    ("caml_typedef.lem", decls), ("record_test.lem", recordText),
    ("pervasives.lem", empty), ("pervasives_extra.lem", empty)])
  unless data == (81, [true, false, true, false, true], [4, 5, 2, 2, 2, 2]) do
    throw (IO.userError s!"unexpected adapter observations {repr data}")
  IO.println "81 linked groups, 11 record observations"

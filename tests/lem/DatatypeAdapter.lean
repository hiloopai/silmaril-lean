module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Numeric.Vector.Defs
import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
import Silmaril.Logic.Lem.Core.Library.Thms
meta import Silmaril.Logic.Lem.Datatype.Adapter.Patterns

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

private abbrev stringHead : TypeCtor := ⟨[], "string", 0, 0⟩

private def integer : TypeCtor := ⟨[], "integer", 0, 0⟩

@[instance_reducible] private def types : TypeModel :=
  ((Numeric.Vector.types .unit).bind integer (fun _ _ => ⟨Int, 0⟩)).bind
    stringHead (fun _ _ => ⟨String, ""⟩)

private def run (sources : Sources) : Check (Nat × List Bool × List Nat × List (List String)) := do
  let fs ← parseSources sources
  let builtins := Numeric.vectorHead :: integer :: scalarTypes
  let env := Datatype.Source.Env.initial.external [] "vector" vector
  (Datatype.Adapter.prepareOver .hol types fs [stringHead] builtins env).bind fun p =>
    let P := p.plan
    let hooks := ((P.withPatterns .hol).combine (numbers P.types) rfl).hooks
    (linkFilesWith _ P.types hooks fs).bind fun b => do
      let _ := b.world.types
      let keys := ["before", "after", "first", "second", "third", "fourth"]
      let ns ← keys.mapM fun x => do
        let c ← b.exported ⟨⟨default, "Use"⟩, [⟨default, x⟩]⟩ .nat
        return (show Nat from c.term.value b.world.runtime Fin.elim0)
      let name : Ty 0 := .named stringHead Fin.elim0 Fin.elim0
      have retained : b.world.types.interpret stringHead = types.interpret stringHead :=
        (congrArg (fun D : TypeModel => D.interpret stringHead) b.files.extension.types_eq).trans
          (p.agrees stringHead (by simp))
      have repr : Val Fin.elim0 name = String :=
        congrArg (fun f : stringHead.Meaning => (f Fin.elim0 _).carrier) retained
      let names ← ["plain", "multiple"].mapM fun x => do
        let c ← b.exported ⟨⟨default, "Use"⟩, [⟨default, x⟩]⟩ (.arr name (.list name))
        let call := c.term.value b.world.runtime Fin.elim0
        return cast (congrArg List repr) (call (cast repr.symm x))
      return (P.families.length, b.claims.map (·.run), ns, names)

private def client := "
open import Record_test
import Basic_typedefs Caml_typedef
module B = Basic_typedefs
module C = Caml_typedef
val copy : B.t32 2 -> vector (vector (vector B.t29 34) 32) 64
let copy x = x
val before : C.idx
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
let names (decl : C.constr_decl) : list C.capitalized_ident =
  match C.aux_constr_names_constr_decl_of_constr_decl decl with
  | [C.CN_id x] -> [x]
  | _ -> []
  end
let plain (s : C.capitalized_ident) = names (C.CD_nullary (C.CN_id s))
let multiple (s : C.capitalized_ident) = names (C.CD_nary (C.CN_id s) [C.TE_any])
"

/-- Exercise the two edges of the unequal-arity group and then call the
function from the stored payload. The injected numeral has type nat. -/
private def indexed (input : String) : Check (List Bool) := do
  let fs ← parseSources [("schema.lem", input), ("use.lem", "
    open import Schema
    val tree : v bool bool bool
    let tree = L (M (fun b -> b) (J 7))
    assert test : match tree with
      | J _ -> false
      | K _ -> false
      | L (M f (J _)) -> f true
      | L _ -> false
    end")]
  (Datatype.Adapter.prepare .hol .unit fs).bind fun p =>
    let hooks := ((p.withPatterns .hol).combine (numbers p.types) rfl).hooks
    (linkFilesWith _ p.types hooks fs).map fun b => b.claims.map Claim.run

/-- Link the pinned Maybe declaration and representation directives, and
the binary tree from the class tests. Only the recursive client is new. -/
private def wrapped (root : String) : IO Unit := do
  let range (name : String) (start count : Nat) := do
    let src ← IO.FS.readFile (root ++ "/" ++ name)
    pure (String.intercalate "\n" (((src.splitOn "\n").drop (start - 1)).take count))
  let maybe ← range "library/maybe.lem" 15 18
  let tree ← range "tests/ident_backend/classes.lem" 15 3
  let deps := [("maybe.lem", maybe), ("classes.lem", tree)]
  let body := "open import Maybe Classes
    type expr = Roll of maybe (bintree expr)
    let empty = Roll Nothing
    let one = Roll (Just (Leaf empty))
    let two = Roll (Just (Node (Leaf empty) (Leaf one)))
    assert ordered : match two with
    | Roll (Just (Node (Leaf (Roll Nothing)) (Leaf (Roll (Just _))))) -> true
    | _ -> false end
    assert reverse : match two with
    | Roll (Just (Node (Leaf (Roll (Just _))) (Leaf (Roll Nothing)))) -> true
    | _ -> false end"
  for t in [Surface.Target.hol, .isabelle] do
    let flags ← IO.ofExcept ((Standard.linkSources t (("expr.lem", body) :: deps)).map
      (fun d => d.development.claims.map Claim.run))
    unless flags == [true, false] do throw (IO.userError "incorrect nested wrapper order")
  IO.println "Pinned Maybe and bintree with a nested recursive client on both profiles"

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected a pinned Lem source tree")
  let basic ← IO.FS.readFile (root ++ "/tests/ident_backend/basic_typedefs.lem")
  let caml ← IO.FS.readFile (root ++ "/examples/ocaml_light/caml_typedef.lem")
  let records ← IO.FS.readFile (root ++ "/tests/backends/record_test.lem")
  let lines := records.splitOn "\n"
  let recordText := String.intercalate "\n" (lines.take 11 ++ (lines.drop 14).take 15)
  let decls := String.intercalate "\n" ((caml.splitOn "\n").take 309)
  let empty := "let {ocaml} inactive = false"
  let data ← IO.ofExcept (run [("use.lem", client), ("basic_typedefs.lem", basic),
    ("caml_typedef.lem", decls), ("record_test.lem", recordText),
    ("pervasives.lem", empty), ("pervasives_extra.lem", empty)])
  unless data == (81, [true, false, true, false, true], [4, 5, 2, 2, 2, 2], [["plain"], ["multiple"]]) do
    throw (IO.userError s!"unexpected adapter observations {repr data}")
  IO.println "81 linked groups, 11 record observations, 2 OCaml Light match branches"
  let coq ← IO.FS.readFile (root ++ "/tests/backends/coq_test.lem")
  let group := String.intercalate "\n" (((coq.splitOn "\n").drop 53).take 6)
  let xs ← IO.ofExcept (indexed group)
  unless xs == [true] do throw (IO.userError "wrong constructor or payload in mutual v/w")
  IO.println "1 additional indexed group, nested match and function payload"
  wrapped root

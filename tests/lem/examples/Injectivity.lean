module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Sugar.Source.Names
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex
import all Init.Data.Order.Factories
meta import Lean.Util.CollectAxioms

/-! # Cmm's unsigned injectivity test

The declaration in [Cmm](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L128)
uses equality at two independent types. The import line is new. Only the
Eq header and the Bool implication declarations are included here.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Tests.Cmm
open scoped Shallow
open Core Elaboration

set_option maxRecDepth 10000
set_option Elab.async false

private def query := lem_files% ["cmm.lem" =>
  "open import Bool Basic_classes
let inj_on f A = (forall (x IN A). (forall (y IN A). (f x = f y) --> (x = y)))",
  "basic_classes.lem" =>
"class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end",
  "bool.lem" =>
"val (-->) [`imp`] : bool -> bool -> bool
let (-->) b1 b2 = match (b1, b2) with
  | (true, false) -> false
  | _ -> true
end"]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : TypeModel) → Standard.Predicates D)

include ok in
theorem checked : (Standard.linkFiles t query.val (some q)).toOption.isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

def linked := query.standardWith t (some q) (checked t ok q)

theorem linked_ok : Standard.linkSources t _ (some q) = .ok (linked t ok q) :=
  query.standardWith_ok (checked t ok q)

abbrev dict (a : Ty 2) := Library.Collections.eqType.dict a

def sig : Scheme :=
  let a := Ty.param (0 : Fin 2)
  let b := Ty.param (1 : Fin 2)
  ⟨2, .arr (dict a) (.arr (dict b) (.arr (.arr a b) (.arr (Sugar.Sets.ty a) .bool)))⟩

def ref := (Shallow.value? (linked t ok q).development ["Cmm", "inj_on"] sig).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

abbrev Dict (α : Type) := (α → α → Bool) × (α → α → Bool) × Bool

variable (A B : HOL.Pointed) (da : Dict A.carrier) (db : Dict B.carrier)
  (f : A.carrier → B.carrier) (p : A.carrier → Bool)

def injOn : Bool :=
  let _ := (linked t ok q).prepared.types
  let k := (linked t ok q).prepared.sets
  let δ : Core.TyEnv 2 := fun i => if i.val == 0 then A else B
  (ref t ok q).apply δ da db f (cast (Sugar.Sets.carrier k δ (.param 0)).symm p)

private def imp : Bool → Bool → Bool :=
  ((Shallow.value? (linked t ok q).development ["Bool", "-->"]
    ⟨0, .arr .bool (.arr .bool .bool)⟩).get (by rcases ok with rfl | rfl <;> lem_rfl)).apply Fin.elim0

private theorem imp_spec (x y : Bool) :
    imp t ok q x y = true ↔ (x = true → y = true) := by
  have h : imp t ok q x y = (!x || y) := by
    rcases ok with rfl | rfl <;> cases x <;> cases y <;> lem_rfl
  rw [h]; cases x <;> cases y <;> decide

private def every : (A.carrier → Bool) → Bool :=
  (q (linked t ok q).prepared.types).val _ .all (fun _ => A)

private theorem every_spec : every t ok q A p = true ↔ ∀ x, p x = true := by
  rw [every, (q _).property]
  simp only [Indreln.Compile.quantifierModel, decide_eq_true_eq]; rfl

private theorem expand : injOn t ok q A B da db f p =
    every t ok q A (fun x => if p x then
      every t ok q A (fun y => if p y then imp t ok q (db.1 (f x) (f y)) (da.1 x y) else true)
      else true) := by
  rcases ok with rfl | rfl <;> lem_rfl

/-- The two tests have no equality laws built into the class. -/
theorem preserves : injOn t ok q A B da db f p = true ↔
    ∀ x, p x = true → ∀ y, p y = true → db.1 (f x) (f y) = true → da.1 x y = true := by
  rw [expand, every_spec]
  simp [every_spec, imp_spec, imp_iff_not_or]

theorem inj_on_iff
    (ha : ∀ x y, da.1 x y = true ↔ x = y) (hb : ∀ x y, db.1 x y = true ↔ x = y) :
    injOn t ok q A B da db f p = true ↔ ∀ x, p x = true → ∀ y, p y = true → f x = f y → x = y := by
  simp only [preserves, ha, hb]

private abbrev bit : HOL.Pointed := ⟨Bool, false⟩
private def bits : Dict bit.carrier := (fun x y => decide (x = y), fun x y => decide (x ≠ y), true)

private theorem bits_eq (x y : bit.carrier) : bits.1 x y = true ↔ x = y :=
  by simp [bits]

example : injOn t ok Standard.fullPredicates bit bit bits bits id (fun _ => true) = true :=
  (inj_on_iff t ok _ bit bit bits bits _ _ bits_eq bits_eq).mpr fun _ _ _ _ h => h

example : injOn t ok Standard.fullPredicates bit bit bits bits (fun _ => false) (fun _ => true) ≠ true := by
  rw [Ne, inj_on_iff t ok _ bit bit bits bits _ _ bits_eq bits_eq]
  exact fun h => Bool.noConfusion (h true rfl false rfl rfl)

private def sourcesOf {ss} (_ : Shallow.Parsed ss) := ss

run_elab do
  for name in [``Classes.Adapter.orderedRequirements_eq, ``linked_ok, ``inj_on_iff] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Tests.Cmm

open Silmaril.Logic.Lem.Tests.Cmm in
/-- Check the pinned slices and the original compiler's inferred parameter order. -/
public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a built checkout of the Lem pin")
  let src ← IO.FS.realPath path
  let slice := fun file start count => do
    let text ← IO.FS.readFile (src / file)
    pure (String.intercalate "\n" (((text.splitOn "\n").drop (start - 1)).take count))
  let source ← slice "examples/cpp/cmm.lem" 128 1
  let cls ← slice "library/basic_classes.lem" 22 4
  let impl ← slice "library/bool.lem" 81 5
  let files := sourcesOf query
  unless files == [("cmm.lem", "open import Bool Basic_classes\n" ++ source),
      ("basic_classes.lem", cls), ("bool.lem", impl)] do
    throw (IO.userError "Cmm or a library slice differs")
  let expected := "val inj_on : forall 'a 'b. (Basic_classes.Eq 'a) (Basic_classes.Eq 'b) => " ++
    "('a -> 'b) -> (set 'a) -> bool"
  IO.FS.withTempDir fun dir => do
    for (name, text) in files do IO.FS.writeFile (dir / name) text
    for target in ["-hol", "-isa"] do
      let r ← IO.Process.output {
        cmd := (src / "lem").toString, cwd := some dir,
        env := #[("LEMLIB", some (src / "library").toString)],
        args := #[target, "-print_env", "-wl", "ign"] ++ (files.map Prod.fst).toArray }
      let printed := String.intercalate " " ((r.stdout.splitOn "\n").map (·.trimAscii.toString))
      unless r.exitCode == 0 && printed.contains expected do
        throw (IO.userError s!"{target} did not report the expected inj_on type. {r.stderr}")
      IO.println s!"{target} {expected}"

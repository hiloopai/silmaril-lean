module

import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Closed
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # The tuple and set operations with reduced imports

Original sites at rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false
noncomputable section

private def files := lem_files% [
  "bool.lem" => "val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end
declare hol      target_rep function (&&) = infix right_assoc 0 `/\\`
declare isabelle target_rep function (&&) = infix `\\<and>`
val (||) [`or`] : bool -> bool -> bool
let (||) b1 b2 = match (b1, b2) with
  | (false, false) -> false
  | _ -> true
end
declare hol      target_rep function (||) = infix `\\/`
declare isabelle target_rep function (||) = infix `\\<or>`",
  "basic_classes.lem" => "open import Bool
type ordering = LT | EQ | GT
class ( Ord 'a )
  val compare                 : 'a -> 'a -> ordering
  val (<)  [`isLess`]         : 'a -> 'a -> bool
  val (<=) [`isLessEqual`]    : 'a -> 'a -> bool
  val (>)  [`isGreater`]      : 'a -> 'a -> bool
  val (>=) [`isGreaterEqual`] : 'a -> 'a -> bool
end
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
let pairLess (x1, x2) (y1, y2) = (x1 < y1) || ((x1 <= y1) && (x2 < y2))
let pairGreater x12 y12 = pairLess y12 x12",
  "set.lem" => "open import Basic_classes Bool
val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool
declare isabelle target_rep function member = infix `\\<in>`
declare hol      target_rep function member = infix `IN`
val filter : forall 'a. SetType 'a => ('a -> bool) -> set 'a -> set 'a
let filter P s = {e | forall (e IN s) | P e}
val split : forall 'a. SetType 'a, Ord 'a => 'a -> set 'a -> set 'a * set 'a
let split p s = (filter ((>) p) s, filter ((<) p) s)
val splitMember : forall 'a. SetType 'a, Ord 'a => 'a -> set 'a -> set 'a * bool * set 'a
let splitMember p s = (filter ((<) p) s, p IN s, filter ((>) p) s)"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def plan (isa : Bool) := Shallow.success
  (Standard.prepare (target isa) files.val (profile := Standard.mathematical (target isa))) (by cases isa <;> lem_rfl)

private def client (isa : Bool) := files.start (plan isa).val (by cases isa <;> lem_rfl)

attribute [local irreducible] client plan

private def checkedVariants (isa : Bool) :=
  let d := client isa
  variants? d.development (.refl _) (standard d)

example (isa : Bool) : (methods? (client isa).development.world).isSome := by cases isa <;> lem_rfl

example (isa : Bool) : (checkedVariants isa).isSome := by cases isa <;> lem_rfl

end
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split

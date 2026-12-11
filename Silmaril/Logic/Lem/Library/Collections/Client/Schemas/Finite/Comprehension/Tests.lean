module

import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Closed.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Polymorphic membership in the original union and dependent product

Reduced imports from rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
(NOTICES/Lem/LICENSE).
-/

namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false
noncomputable section

private def files := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
declare hol      target_rep function not x = `~` x
declare isabelle target_rep function not x = `\\<not>` x
val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end
declare hol      target_rep function (&&) = infix right_assoc 0 `/\\`
declare isabelle target_rep function (&&) = infix `\\<and>`
val (<->) [`equiv`] : bool -> bool -> bool
let (<->) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | (false, false) -> true
  | _ -> false
end
declare hol      target_rep function (<->) = infix `<=>`
declare isabelle target_rep function (<->) = infix `\\<longleftrightarrow>`",
  "basic_classes.lem" => "type ordering = LT | EQ | GT
val defaultCompare   : forall 'a. 'a -> 'a -> ordering
declare hol      target_rep function defaultCompare =
declare isabelle target_rep function defaultCompare =
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
default_instance forall 'a. ( SetType 'a )
  let setElemCompare = defaultCompare
end",
  "set.lem" => "open import Basic_classes Bool
val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool
declare isabelle target_rep function member = infix `\\<in>`
declare hol      target_rep function member = infix `IN`
val bigunion : forall 'a. SetType 'a => set (set 'a) -> set 'a
let bigunion bs = {x | forall (s IN bs) (x IN s) | true}
declare hol      target_rep function bigunion = `BIGUNION`
declare isabelle target_rep function bigunion = `\\<Union>`
lemma bigunion_in: (forall e bs. e IN bigunion bs <-> (exists s. s IN bs && e IN s))
val sigma : forall 'a 'b. SetType 'a, SetType 'b => set 'a -> ('a -> set 'b) -> set ('a * 'b)
let sigma sa sb = { (a, b) | forall (a IN sa) (b IN sb a) | true }
declare isabelle target_rep function sigma = `Sigma`
declare hol      target_rep function sigma = `SET_SIGMA`
lemma Sigma_2: (forall sa sb a b. ((a, b) IN sigma sa sb) <-> ((a IN sa) && (b IN sb a)))"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def plan (isa : Bool) := Shallow.success
  (Standard.prepare (target isa) files.val (profile := Standard.mathematical (target isa))) (by cases isa <;> lem_rfl)

private def client (isa : Bool) := files.start (plan isa).val (by cases isa <;> lem_rfl)

attribute [local irreducible] client plan

private def check {t ss} (d : Standard.Linked t ss) : (i : Site) → Option (Certificate d.development i.key) :=
  Comprehension.prove? d.development (standard d) (.refl _) (d.development.files.extension.types_eq.symm ▸ d.prepared.carriers)

private def read (isa : Bool) := check (client isa)

example : (read false .sigma).isSome := by lem_rfl
example : (read true .sigma).isSome := by lem_rfl
example : (read false .big).isSome := by lem_rfl
example : (read true .big).isSome := by lem_rfl
example : (read false .cross).isNone := by lem_rfl

end
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension

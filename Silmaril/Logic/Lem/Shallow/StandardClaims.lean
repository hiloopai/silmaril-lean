module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Shallow.Manual
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Polymorphic claims under the standard logical policy

Selected declarations of Bool, Basic_classes, Tuple and Maybe at
rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
The import lists are local. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.StandardClaims
open Core

namespace Tuple

def files := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end",
  "basic_classes.lem" => "open import Bool
class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
val unsafe_structural_inequality : forall 'a. 'a -> 'a -> bool
let unsafe_structural_inequality x y = not (unsafe_structural_equality x y)
default_instance forall 'a. (Eq 'a)\x20
  let (=) = unsafe_structural_equality
  let (<>) = unsafe_structural_inequality
end
let inline {hol;isabelle} (=)  = unsafe_structural_equality
let inline {hol;isabelle} (<>) = unsafe_structural_inequality
val pairEqual : forall 'a 'b. Eq 'a, Eq 'b => ('a * 'b) -> ('a * 'b) -> bool
let pairEqual (a1, b1) (a2, b2) = (a1 = a2) && (b1 = b2)
let inline {hol;isabelle} pairEqual = unsafe_structural_equality
instance forall 'a 'b. Eq 'a, Eq 'b => (Eq ('a * 'b))
  let (=) = pairEqual
  let (<>) x y = not (pairEqual x y)
end",
  "tuple.lem" => "open import Basic_classes
val fst : forall 'a 'b. 'a * 'b -> 'a
let fst (v1, v2) = v1
val snd : forall 'a 'b. 'a * 'b -> 'b
let snd (v1, v2) = v2
lemma fst_snd: (forall v. v = (fst v, snd v))"]
noncomputable section

def linked := lem_standard% files .hol with Standard.fullPredicates
theorem replay : Standard.linkSources .hol _ (some Standard.fullPredicates) = .ok linked :=
  files.standardWith_ok (by decide +kernel)

def goal := lem_goal% linked.development ["Tuple", "fst_snd"]

/-- Equality, inequality and the empty Boolean tail of the dictionary. -/
def dict (a : Ty 2) :=
  let rel := a.arr (a.arr .bool)
  rel.prod (rel.prod .bool)

def ctx : Ctx 2 3 :=
  let v : Ctx 2 1 := fun _ => .prod (.param 0) (.param 1)
  (v.push (dict (.param 1))).push (dict (.param 0))

/-- The pair instance selects the original inline structural comparison.
No property of the two payload dictionaries is needed. -/
def native (D : TypeModel) : Prop :=
  ∀ (δ : TyEnv 2) (ρ : @Env _ _ D δ ctx),
    Manual.cmp ⟨_, ((δ 0).point, (δ 1).point)⟩ (ρ 2) ((ρ 2).1, (ρ 2).2) = true

theorem native_holds (D : TypeModel) : native D := by
  intro δ ρ
  exact (Manual.cmp_iff _ _ _).mpr rfl

theorem fst_snd : goal.Holds := by
  lem_show native linked.prepared.types
  exact native_holds _

def isabelle := lem_standard% files .isabelle with Standard.fullPredicates
def isabelleGoal := lem_goal% isabelle.development ["Tuple", "fst_snd"]

theorem fst_snd_isabelle : isabelleGoal.Holds := by
  lem_show native isabelle.prepared.types
  exact native_holds _

end
end Tuple

namespace Maybe

def files := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end",
  "basic_classes.lem" => "open import Bool
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
let inline {hol;isabelle} (=)  = unsafe_structural_equality",
  "maybe.lem" => "open import Bool Basic_classes
type maybe 'a =\x20
  | Nothing
  | Just of 'a
val isJust : forall 'a. maybe 'a -> bool
let isJust mb = match mb with\x20
  | Just _ -> true
  | Nothing -> false
end
val isNothing : forall 'a. maybe 'a -> bool
let isNothing mb = match mb with\x20
  | Just _ -> false
  | Nothing -> true
end
lemma isJustNothing: (
  (forall x. isNothing x = not (isJust x)) &&
  (forall v. isJust (Just v)) &&
  (isNothing Nothing))"]
noncomputable section
def linked := lem_standard% files .hol with Standard.fullPredicates
def goal := lem_goal% linked.development ["Maybe", "isJustNothing"]

/-- Two independent quantified inputs and a third payload for Nothing.
Neither universal is moved across the imported Boolean operator. -/
theorem independent : goal.claim.body.params.length = 3 ∧ goal.claim.body.locals = [] :=
  ⟨by lem_rfl, by lem_rfl⟩

end
end Maybe

namespace Negative

def files := lem_files% ["bad.lem" => "class ( Test 'a )
  val test : 'a -> bool
end
val (&&) : bool -> bool -> bool
let (&&) a b = false
lemma both : (forall x. test x) && (forall x. test x)"]
noncomputable def linked := lem_standard% files .hol with Standard.fullPredicates
noncomputable def both := lem_goal% linked.development ["Bad", "both"]

def dict (i : Fin 2) : Ty 2 := .prod (.arr (.param i) .bool) .bool
def ctx : Ctx 2 2 := ((show Ctx 2 0 from Fin.elim0).push (dict 1)).push (dict 0)

theorem refutes : ¬both.Holds := by
  lem_show ¬ ∀ (δ : TyEnv 2) (_ : @Env _ _ linked.prepared.types δ ctx), false = true
  intro h
  let δ : TyEnv 2 := fun _ => ⟨Unit, ()⟩
  exact Bool.noConfusion (h δ (fun i => (@Ty.denote _ linked.prepared.types δ (ctx i)).point))

-- The two nested universals require the full predicate model.
example : (Standard.linkFiles .hol files.val).isOk = false := by lem_rfl

end Negative
end Silmaril.Logic.Lem.Shallow.StandardClaims

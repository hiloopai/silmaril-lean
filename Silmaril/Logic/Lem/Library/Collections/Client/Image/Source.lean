module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Thms
public import Silmaril.Logic.Lem.Shallow.Focused
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Development.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Set.map and the Set_extra.lfp_empty assertion in Standard

Excerpts from rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
with reduced imports (NOTICES/Lem/LICENSE).
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Image
open Core Elaboration Recursion.Iteration.Sets
open scoped Shallow
set_option maxRecDepth 60000

def files := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
let inline {hol;isabelle} (=)  = unsafe_structural_equality
type ordering = LT | EQ | GT
val defaultCompare   : forall 'a. 'a -> 'a -> ordering
declare hol      target_rep function defaultCompare =\x20
declare isabelle target_rep function defaultCompare =\x20
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end
default_instance forall 'a. ( SetType 'a )\x20
  let setElemCompare = defaultCompare
end",
  "set.lem" => "open import Basic_classes
val (union) : forall 'a. SetType 'a => set 'a -> set 'a -> set 'a
declare hol      target_rep function (union) = infix `UNION`
declare isabelle target_rep function (union) = infix `\\<union>`
val isSubsetOf : forall 'a. SetType 'a => set 'a -> set 'a -> bool
declare hol      target_rep function isSubsetOf = infix `SUBSET`
declare isabelle target_rep function isSubsetOf = infix `\\<subseteq>`
let inline (subset) = isSubsetOf
val map : forall 'a 'b. SetType 'a, SetType 'b => ('a -> 'b) -> set 'a -> set 'b (* before image *)
let map f s = { f e | forall (e IN s) | true }
declare hol      target_rep function map = `IMAGE`
declare isabelle target_rep function map = `Set.image`",
  "set_extra.lem" => "open import Basic_classes Set
val leastFixedPointUnbounded : forall 'a. SetType 'a => (set 'a -> set 'a) -> set 'a -> set 'a
let rec leastFixedPointUnbounded f x =
   let fx = f x in
   if fx subset x then x
   else leastFixedPointUnbounded f (fx union x)
declare isabelle target_rep function leastFixedPointUnbounded f s = `LemExtraDefs.unbounded_lfp` s f
assert lfp_empty: leastFixedPointUnbounded (map (fun x -> x)) ({} : set nat) = {}"]

noncomputable section

variable (isa : Bool)

def prepared := Shallow.success (Standard.prepare (target isa) files.val (profile := Standard.mathematical (target isa)))
  (by cases isa <;> lem_rfl)
def linked := files.start (prepared isa).val (by cases isa <;> lem_rfl)

theorem linked_ok : Standard.linkSources (target isa) _ (profile := Standard.mathematical (target isa)) =
    .ok (linked isa) :=
  files.start_standard_ok (prepared isa).property _

attribute [local irreducible] linked prepared

def mapScheme : Scheme :=
  ⟨2, .arr .bool (.arr .bool (.arr (.arr (.param 0) (.param 1)) (.arr (set (.param 0)) (set (.param 1)))))⟩

def imageRef := (Shallow.value? (linked isa).development ["Set","map"] mapScheme).get
  (by cases isa <;> lem_rfl)

/-- Observe the ordinary, polymorphic image definition on Boolean predicates. -/
def applied (δ : TyEnv 2) (d e : Bool) (f : (δ 0).carrier → (δ 1).carrier)
    (s : (δ 0).carrier → Bool) : (δ 1).carrier → Bool :=
  let c := (linked isa).prepared.carriers
  c.pred δ (.param 1) ((imageRef isa).apply δ d e f ((c.pred δ (.param 0)).symm s))

def goal := Shallow.namedObligation (linked isa).development ["Set_extra", "lfp_empty"]
  (by cases isa <;> lem_rfl)

end
end Silmaril.Logic.Lem.Library.Collections.Client.Image

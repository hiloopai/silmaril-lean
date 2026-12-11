module

public import Silmaril.Logic.Lem.Shallow.Batch
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The original bounded and unbounded Set iterations under Standard -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Sets
open Core
open scoped Shallow
set_option maxRecDepth 60000

/-- Pinned excerpts at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
with reduced imports. See NOTICES/Lem/LICENSE. -/
def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "set.lem" => "open import Basic_classes
val (union) : forall 'a. SetType 'a => set 'a -> set 'a -> set 'a
declare hol      target_rep function (union) = infix `UNION`
declare isabelle target_rep function (union) = infix `\\<union>`
val isSubsetOf : forall 'a. SetType 'a => set 'a -> set 'a -> bool
declare hol      target_rep function isSubsetOf = infix `SUBSET`
declare isabelle target_rep function isSubsetOf = infix `\\<subseteq>`
let inline (subset) = isSubsetOf
val leastFixedPoint : forall 'a. SetType 'a\x20
  => nat -> (set 'a -> set 'a) -> set 'a -> set 'a
let rec leastFixedPoint bound f x =
  match bound with
  | 0 -> x
  | bound'+1 -> let fx = f x in
                  if fx subset x then x
                  else leastFixedPoint bound' f (fx union x)
  end

declare {isabelle} termination_argument leastFixedPoint = automatic",
  "set_extra.lem" => "open import Basic_classes Set
val leastFixedPointUnbounded : forall 'a. SetType 'a => (set 'a -> set 'a) -> set 'a -> set 'a
let rec leastFixedPointUnbounded f x =
   let fx = f x in
   if fx subset x then x
   else leastFixedPointUnbounded f (fx union x)

declare isabelle target_rep function leastFixedPointUnbounded f s = `LemExtraDefs.unbounded_lfp` s f"]

def sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) files
def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

abbrev state : Ty 1 := Library.Collections.set (.param 0)
def key : Kind → Elaboration.Key
  | .bounded => ["Set", "leastFixedPoint"]
  | .unbounded => ["Set_extra", "leastFixedPointUnbounded"]

def scheme (k : Kind) : Scheme := ⟨1, .arr .bool (k.type state)⟩

noncomputable section
variable (isa : Bool)

def prepared := Shallow.success (Standard.prepare (target isa) files.val (profile := Standard.mathematical (target isa)))
  (by cases isa <;> lem_rfl)
def project := files.start (prepared isa).val (by cases isa <;> lem_rfl)
abbrev types := (project isa).prepared.types

theorem linked_ok :
    Standard.linkSources (target isa) sources (profile := Standard.mathematical (target isa)) = .ok (project isa) :=
  files.start_standard_ok (prepared isa).property _

def value (k : Kind) := (Shallow.value? (project isa).development (key k) (scheme k)).get
  (by cases isa <;> cases k <;> lem_rfl)
def subset := (Shallow.value? (project isa).development ["Set","isSubsetOf"] Library.Collections.Op.subset.profile.lower).get
  (by cases isa <;> lem_rfl)
def union := (Shallow.value? (project isa).development ["Set","union"] Library.Collections.Op.union.profile.lower).get
  (by cases isa <;> lem_rfl)

abbrev Carrier (δ : TyEnv 1) := @Val _ (types isa) δ state

def loop (δ : TyEnv 1) (dm : Bool) (f : Carrier isa δ → Carrier isa δ) : Loop (Carrier isa δ) :=
  ⟨fun x => (subset isa).apply δ dm (f x) x, fun x => (union isa).apply δ dm (f x) x⟩

def fallback (δ : TyEnv 1) : Carrier isa δ := (@Ty.denote _ (types isa) δ state).point

def allNat := ForallNat.ofModel (Standard.fullPredicates (types isa)).val (Standard.fullPredicates (types isa)).property

end
end Silmaril.Logic.Lem.Recursion.Iteration.Sets

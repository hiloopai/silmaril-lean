module

public import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Source declarations for the four polymorphic Maybe lemmas

Selected declarations of Bool, Basic_classes, Function and Maybe at
rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.MaybeClaims
open Core Library.Structural

def booleans := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
val (&&) [`and`] : bool -> bool -> bool
let (&&) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | _ -> false
end
val (<->) [`equiv`] : bool -> bool -> bool
let (<->) b1 b2 = match (b1, b2) with
  | (true, true) -> true
  | (false, false) -> true
  | _ -> false
end"]

def rest := lem_files% [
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
instance (Eq bool)
  let (=) = equiv
  let (<>) x y = not (equiv x y)
end",
  "function.lem" => "val id : forall 'a. 'a -> 'a
let id x = x",
  "maybe.lem" => "open import Bool Basic_classes Function
type maybe 'a =\x20
  | Nothing
  | Just of 'a

val maybeEqual : forall 'a. Eq 'a => maybe 'a -> maybe 'a -> bool
val maybeEqualBy : forall 'a. ('a -> 'a -> bool) -> maybe 'a -> maybe 'a -> bool

let maybeEqualBy eq x y = match (x,y) with
  | (Nothing, Nothing) -> true
  | (Nothing, Just _) -> false
  | (Just _, Nothing) -> false
  | (Just x', Just y') -> (eq x' y')
end
let inline maybeEqual = maybeEqualBy (=)

let inline {hol;isabelle} maybeEqual = unsafe_structural_equality

instance forall 'a. Eq 'a => (Eq (maybe 'a))
  let (=) = maybeEqual
  let (<>) x y = not (maybeEqual x y)
end
val maybe : forall 'a 'b. 'b -> ('a -> 'b) -> maybe 'a -> 'b
let maybe d f mb = match mb with\x20
  | Just a -> f a
  | Nothing -> d
end
declare isabelle target_rep function maybe = `case_option`
declare hol      target_rep function maybe d f mb = `option_CASE` mb d f
val isJust : forall 'a. maybe 'a -> bool
let isJust mb = match mb with\x20
  | Just _ -> true
  | Nothing -> false
end

declare hol      target_rep function isJust = `IS_SOME`
declare isabelle target_rep function isJust x = not (unsafe_structural_equality x Nothing)
val isNothing : forall 'a. maybe 'a -> bool
let isNothing mb = match mb with\x20
  | Just _ -> false
  | Nothing -> true
end

declare hol      target_rep function isNothing = `IS_NONE`
declare isabelle target_rep function isNothing x = (unsafe_structural_equality x Nothing)
lemma isJustNothing: (
  (forall x. isNothing x = not (isJust x)) &&
  (forall v. isJust (Just v)) &&
  (isNothing Nothing))
val fromMaybe : forall 'a. 'a -> maybe 'a -> 'a
let fromMaybe d mb = match mb with
   | Just v  -> v
   | Nothing -> d
end
let inline {isabelle;hol} fromMaybe d = maybe d id
lemma fromMaybe: (
  (forall d v. fromMaybe d (Just v) = v) &&
  (forall d. fromMaybe d Nothing = d))
val map : forall 'a 'b. ('a -> 'b) -> maybe 'a -> maybe 'b\x20
let map f = maybe Nothing (fun v -> Just (f v))

declare hol      target_rep function map = `OPTION_MAP`
declare isabelle target_rep function map = `map_option`
lemma maybe_map: (
  (forall f. map f Nothing = Nothing) &&
  (forall f v. map f (Just v) = Just (f v)))
val bind : forall 'a 'b. maybe 'a -> ('a -> maybe 'b) -> maybe 'b\x20
let bind mb f = maybe Nothing f mb

declare isabelle target_rep function bind = `Option.bind`
declare hol      target_rep function bind = `OPTION_BIND`
lemma maybe_bind: (
  (forall f. bind Nothing f = Nothing) &&
  (forall f v. bind (Just v) f = (f v)))"]

def files := booleans.append rest

noncomputable section
variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)

def prepared := success (Standard.prepare t files.val (some Standard.fullPredicates))
  (by rcases ht with rfl | rfl <;> lem_rfl)

/-- Use the allocated schema, retaining its list of prior heads. -/
def family := (prepared t ht).val.groups.families[0]'(by rcases ht with rfl | rfl <;> decide +kernel)
def prior := (family t ht).schema.header.old
def checked : Source.Checked (prepared t ht).val.groups (Maybe.header (prior t ht)) (Maybe.group (prior t ht)) :=
  ⟨family t ht, by rcases ht with rfl | rfl <;> lem_rfl,
    by rcases ht with rfl | rfl <;> lem_rfl, by rcases ht with rfl | rfl <;> lem_rfl,
    Source.shape_injective (by rcases ht with rfl | rfl <;> lem_rfl)⟩

end
end Silmaril.Logic.Lem.Shallow.MaybeClaims

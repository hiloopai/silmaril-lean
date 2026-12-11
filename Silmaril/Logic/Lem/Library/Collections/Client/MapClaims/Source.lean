module

public import Silmaril.Logic.Lem.Shallow.Batch
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Development.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # The two unnegated Map.all assertions in the Standard mathematical model

Selected definitions, signatures, printers and original claims from rems-project/lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd with reduced imports (NOTICES/Lem/LICENSE).
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.MapClaims
open Core Elaboration
open scoped Shallow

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
end"]

def files := booleans.append (lem_files% [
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
  "num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
val natFromNumeral : numeral -> nat
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end",
  "maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a",
  "map.lem" => "open import Bool Basic_classes Maybe Num
type map 'k 'v
class ( MapKeyType 'a )
  val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering
end
default_instance forall 'a. SetType 'a => ( MapKeyType 'a )
  let mapKeyCompare = setElemCompare
 end
val empty : forall 'k 'v. MapKeyType 'k => map 'k 'v
val insert    : forall 'k 'v. MapKeyType 'k => 'k -> 'v -> map 'k 'v -> map 'k 'v
val lookup          : forall 'k 'v. MapKeyType 'k => 'k -> map 'k 'v -> maybe 'v
val all : forall 'k 'v. MapKeyType 'k, Eq 'v => ('k -> 'v -> bool) -> map 'k 'v -> bool\x20
let all P m = (forall k v. (P k v && (lookup k m = Just v)))
declare isabelle target_rep function all = `map_all`
declare hol target_rep function all P = `FEVERY` (uncurry P)
assert all_0: (all (fun _k v -> v) (insert 36 true (insert (16 : nat) true empty)))
assert all_2: (all (fun _k v -> not v) (insert 36 false (insert (16 : nat) false empty)))"])

noncomputable section

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def prepared :=
  Shallow.success (Standard.prepare t files.val (profile := Standard.mathematical t))
    (by rcases on with rfl | rfl <;> lem_rfl)

theorem ready :
    let p := (prepared t on).val
    (linkFilesWith p.rules p.types p.hooks files.val).toOption.isSome := by
  rcases on with rfl | rfl <;> lem_rfl

def linked := files.start (prepared t on).val (ready t on)

theorem linked_ok : Standard.linkSources t _ (profile := Standard.mathematical t) = .ok (linked t on) :=
  files.start_standard_ok (prepared t on).property (ready t on)

attribute [local irreducible] linked prepared

/-- The Boolean witness is the value rejected by the assertion's predicate. -/
def key : Bool → Key
  | false => ["Map", "all_0"]
  | true => ["Map", "all_2"]

variable (bad : Bool)

def goal := Shallow.namedObligation (linked t on).development (key bad)
  (by rcases on with rfl | rfl <;> cases bad <;> lem_rfl)

theorem closed : (goal t on bad).claim.concrete?.isSome := by
  rcases on with rfl | rfl <;> cases bad <;> lem_rfl

def result := ((goal t on bad).claim.concrete?.get (closed t on bad)).run

end
end Silmaril.Logic.Lem.Library.Collections.Client.MapClaims

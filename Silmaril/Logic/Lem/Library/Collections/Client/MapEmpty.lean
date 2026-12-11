module

public import Silmaril.Logic.Lem.Shallow.Batch
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Development.Source.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Map.member_empty in the Standard mathematical model

Selected definitions, signatures and original claim from rems-project/lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd with reduced imports (NOTICES/Lem/LICENSE).
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.MapEmpty
open Core Elaboration
open scoped Shallow

def files := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end",
  "basic_classes.lem" => "class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
type ordering = LT | EQ | GT
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "set.lem" => "open import Basic_classes
val (IN) [`member`] : forall 'a. SetType 'a => 'a -> set 'a -> bool\x20",
  "map.lem" => "open import Bool Basic_classes Set
type map 'k 'v
class ( MapKeyType 'a )
  val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering
end
val empty : forall 'k 'v. MapKeyType 'k => map 'k 'v
val domain : forall 'k 'v. MapKeyType 'k, SetType 'k => map 'k 'v -> set 'k
val member          : forall 'k 'v. MapKeyType 'k, SetType 'k, Eq 'k => 'k -> map 'k 'v -> bool
let inline member k m = k IN domain m
lemma member_empty : (forall k. not (member k empty))"]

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

def goal := Shallow.namedObligation (linked t on).development ["Map", "member_empty"]
  (by rcases on with rfl | rfl <;> lem_rfl)

/-- Two type parameters, three residual class inputs and one key.
The empty domain is independent of all those inputs. -/
theorem shape :
    let q := (goal t on).claim.body
    (q.sentence.params, q.sentence.depth) = (2, 4) := by
  rcases on with rfl | rfl <;> lem_rfl

theorem member_empty : (goal t on).Holds := by
  rcases on with rfl | rfl <;> intro δ ρ <;> lem_rfl

open Development
attribute [local irreducible] prepared linked goal

theorem hol4_holds (V : HOL4.FromLem.Family.Supply) :
    ((hol4 V).I.obj (adapted (linked .hol (.inl rfl)).development)).Entails ∅
      (HOL4.FromLem.Family.sentence V (goal .hol (.inl rfl)).claim.sentence) :=
  (obligation_target_iff _ ((toHOL4 V).ρ.app _) (hol4_expansive V _)).mp (member_empty .hol (.inl rfl))

theorem isabelle_holds :
    (isabelle.I.obj (adapted (linked .isabelle (.inr rfl)).development)).Entails ∅
      (ToIsabelle.translate (goal .isabelle (.inr rfl)).claim.sentence) :=
  (obligation_target_iff _ (toIsabelle.ρ.app _) (isabelle_expansive _)).mp
    (member_empty .isabelle (.inr rfl))

end
end Silmaril.Logic.Lem.Library.Collections.Client.MapEmpty

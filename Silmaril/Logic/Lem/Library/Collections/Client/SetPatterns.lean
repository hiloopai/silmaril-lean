module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Development.Source.Thms
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Three pinned Set pattern assertions in the Standard mathematical model

Original SetType, constructors, family and assertions from rems-project/lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd with reduced imports (NOTICES/Lem/LICENSE).
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.SetPatterns
open Core Elaboration
open scoped Shallow

def files := lem_files% [
  "bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end",
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end
val natFromNumeral : numeral -> nat
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end",
  "set.lem" => "open import Bool Basic_classes Num
val empty : forall 'a. SetType 'a => set 'a\x20
val singleton : forall 'a. SetType 'a => 'a -> set 'a
let inline ~{ocaml;coq} singleton x = {x}
val set_case : forall 'a 'b. SetType 'a => set 'a -> 'b -> ('a -> 'b) -> 'b -> 'b
declare pattern_match inexhaustive set 'a = [ empty; singleton ] set_case
assert set_patterns_0: (
  match ({} : set nat) with
    | empty -> true
    | _ -> false
  end
)
assert set_patterns_1: not (
  match {(2:nat)} with
    | empty -> true
    | _ -> false
  end
)
assert set_patterns_2: not (
  match {(3 : nat); 4} with
    | empty -> true
    | _ -> false
  end
)",
  "client.lem" => "open import Num
let points = ((2 : nat), ((3 : nat), (4 : nat)))"]

noncomputable section

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def batch :=
  Shallow.success (Standard.linkFiles t files.val (profile := Standard.mathematical t))
    (by rcases on with rfl | rfl <;> lem_rfl)

def linked := Standard.Linked.mk (batch t on).val.1 ⟨files.val, files.property, (batch t on).val.2⟩

theorem linked_ok : Standard.linkSources t _ (profile := Standard.mathematical t) = .ok (linked t on) :=
  Standard.linkSources_of_files files.property (batch t on).property

/-- No schema may disappear from this list. -/
def observations :=
  let b := (linked t on).development
  b.obligations.map fun (q : Obligation b.world) => (q.key, q.concrete?.map Claim.run)

private def neg (b : Bool) := if b then false else true

/-- The set display is existential membership over the list of values. -/
private def literal (xs : List Nat) (y : Nat) : Bool :=
  neg (xs.foldr (fun x b => if neg (decide (x = y)) then b else false) true)

private def test (xs : List Nat) : Bool :=
  let hit := Sets.cases (Sets.elements (literal xs)) true (fun _ => false) false
  if (if hit then true else false) then true else false

private theorem test_cons (x : Nat) (xs : List Nat) : test (x :: xs) = false := by
  have mem : x ∈ Sets.elements (literal (x :: xs)) := by simp [Sets.elements, literal, neg]
  simp [test, Sets.cases, Set.Nonempty.ne_empty ⟨x, mem⟩]

private def deny (b : Bool) :=
  let u := (Shallow.value? (linked t on).development ["Bool", "not"] ⟨0, .arr .bool .bool⟩).get
    (by rcases on with rfl | rfl <;> lem_rfl)
  u.apply Fin.elim0 b

private theorem deny_false : deny t on false = true := by
  rcases on with rfl | rfl <;> lem_rfl

/-- Keep the converted values abstract. Nonemptiness requires no
arithmetic property of the numeral instance. -/
private def points : Nat × Nat × Nat :=
  ((Shallow.value? (linked t on).development ["Client", "points"]
    ⟨0, .prod .nat (.prod .nat .nat)⟩).get (by rcases on with rfl | rfl <;> lem_rfl)).apply Fin.elim0

private theorem view : observations t on =
    [(["Set", "set_patterns_0"], some (test [])),
     (["Set", "set_patterns_1"], some (deny t on (test [(points t on).1]))),
     (["Set", "set_patterns_2"], some (deny t on (test [(points t on).2.1, (points t on).2.2])))] := by
  rcases on with rfl | rfl <;> lem_rfl

theorem observed : observations t on =
    [(["Set", "set_patterns_0"], some true),
     (["Set", "set_patterns_1"], some true),
     (["Set", "set_patterns_2"], some true)] := by
  rw [view, test_cons, test_cons, deny_false]
  simp [test, literal, neg, Sets.elements, Sets.cases_empty]

private theorem lifted {w : World} (q : Obligation w) (ok : q.concrete?.map Claim.run = some true) :
    q.sentence.holds (Development.runtime w) := by
  obtain ⟨k, kind, e, ns, o, (a | b), ext⟩ := q
  · exact (Development.concrete_iff ⟨k, kind, e, ns, o, a, ext⟩).mpr (Option.some.inj ok)
  · cases ok

theorem holds {k} (q : Shallow.NamedObligation (linked t on).development k) : q.Holds := by
  have h : (q.claim.key, q.claim.concrete?.map Claim.run) ∈ observations t on :=
    List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some q.found, rfl⟩
  rw [observed] at h
  exact lifted q.claim (by simpa using List.mem_map_of_mem (f := Prod.snd) h)

end
end Silmaril.Logic.Lem.Library.Collections.Client.SetPatterns

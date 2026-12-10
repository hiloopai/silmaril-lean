module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.Repr
import all Silmaril.Logic.Lem.Classes.Adapter.Defs

/-! # Named exports of two pinned polymorphic recursive declarations

The source blocks come from library/list.lem (593–602) and
library/num.lem (366–375) at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
See NOTICES/Lem/LICENSE. The numerical imports below are a small
executable prelude. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Examples
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 40000

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

namespace Replicate

def files := lem_files% ["list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a
val replicate : forall 'a. nat -> 'a -> list 'a
let rec replicate n x =
  match n with
    | 0 -> []
    | n' + 1 -> x :: replicate n' x
  end
declare termination_argument replicate = automatic

declare isabelle target_rep function replicate = `List.replicate`
declare hol      target_rep function replicate = `REPLICATE`"]

def project (isa : Bool) := files.standard (target isa) (by cases isa <;> lem_rfl)

def symbol (isa : Bool) := (Shallow.value? (project isa).development ["List", "replicate"] ⟨1, Kind.repeat.type⟩).get
  (by cases isa <;> lem_rfl)

theorem linked_ok (isa : Bool) : Standard.linkSources (target isa) _ = .ok (project isa) := files.standard_ok _

def value (isa : Bool) (δ : TyEnv 1) : Nat → (δ 0).carrier → List (δ 0).carrier :=
  (symbol isa).apply δ

theorem linked (isa : Bool) (δ : TyEnv 1) : value isa δ = List.replicate := by
  cases isa <;> lem_rfl

theorem length (isa : Bool) (δ : TyEnv 1) (n : Nat) (x : (δ 0).carrier) :
    (value isa δ n x).length = n := by rw [linked, List.length_replicate]

theorem index (isa : Bool) (δ : TyEnv 1) (n i : Nat) (x : (δ 0).carrier) (h : i < n) :
    (value isa δ n x)[i]? = some x := by rw [linked]; simp [h]

end Replicate

namespace Power
open Library

def files := lem_files% ["num.lem" => "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
val natDiv : nat -> nat -> nat
val natMod : nat -> nat -> nat
val natLessEqual : nat -> nat -> bool
let (/) = natDiv
let (mod) = natMod
let (=) x y = if natLessEqual x y then natLessEqual y x else false
val gen_pow_aux : forall 'a. ('a -> 'a -> 'a) -> 'a -> 'a -> nat -> 'a
let rec gen_pow_aux (mul : 'a -> 'a -> 'a) (a : 'a) (b : 'a) (e : nat) =
   match e with
     | 0 -> a (* cannot happen, call discipline guarentees e >= 1 *)
     | 1 -> mul a b
     | (e' + 2) -> let e'' = e / 2 in
                   let a' = (if (e mod 2) = 0 then a else mul a b) in
                   gen_pow_aux mul a' (mul b b) e''
   end
declare termination_argument gen_pow_aux = automatic"]

/-- A kernel replay with definitionally equal scalar carriers. Only
the common natDiv and natMod entries of the integral catalogue are
required. Application clients can use Standard instead (see Tests). -/
abbrev D := Scalar.types .unit

def ops (t : Surface.Target) : Numbers.Catalogue D :=
  ⟨t, [], (Numbers.integral .isabelle .unit).take 2⟩

def policy (t : Surface.Target) :=
  let num := (ops t).rules
  let cls := Classes.Adapter.rules t
  let lib := Library.Adapter.rules t .unit
  let recurs := Recursion.Source.policy t
  (num.union recurs rfl).union (cls.union lib rfl) rfl

def hooks (t : Surface.Target) : Hooks (some (policy t)) D :=
  let num := (ops t).rules
  let cls := Classes.Adapter.rules t
  let lib := Library.Adapter.rules t .unit
  let recurs := Recursion.Source.policy t
  let both := Component.right (D := D) (a := num.union recurs rfl) (b := cls.union lib rfl) rfl
  let ci := (Component.left (a := cls) (b := lib) rfl).trans both
  let li := (Component.right (a := cls) (b := lib) rfl).trans both
  let a := (ops t).adapter.combine (Recursion.Source.adapter t D) rfl
  let b := (Classes.Adapter.adapter t D).combine (Library.Adapter.adapter t .unit) rfl
  (Classes.Adapter.numerals ci li rfl).orElse (a.combine b rfl).hooks

def project (isa : Bool) := files.link (policy (target isa)) D (hooks (target isa)) (by cases isa <;> lem_rfl)

def symbol (isa : Bool) :=
  (Shallow.value? (project isa).development ["Num", "gen_pow_aux"] ⟨1, Kind.square.type⟩).get
    (by cases isa <;> lem_rfl)

theorem linked_ok (isa : Bool) :
    Elaboration.linkSourcesWith (policy (target isa)) D (hooks (target isa)) _ = .ok (project isa) :=
  files.link_ok _

def test (j : Nat) : Bool := if decide (j % 2 ≤ 0) then decide (0 ≤ j % 2) else false

theorem parity (j : Nat) : test j = true ↔ j % 2 = 0 := by simp [test]

def value (isa : Bool) (δ : TyEnv 1) :
    let A := (δ 0).carrier
    (A → A → A) → A → A → Nat → A :=
  (symbol isa).apply δ

theorem linked (isa : Bool) (δ : TyEnv 1) : value isa δ = square test := by
  cases isa <;> lem_rfl

theorem power (isa : Bool) (δ : TyEnv 1) [Monoid (δ 0).carrier] (a b : (δ 0).carrier) (n : Nat) :
    value isa δ (· * ·) a b n = a * b ^ n := by
  rw [linked]
  exact square_eq_pow test (fun j _ => parity j) a b n

end Power
end Silmaril.Logic.Lem.Recursion.NatMatch.Examples

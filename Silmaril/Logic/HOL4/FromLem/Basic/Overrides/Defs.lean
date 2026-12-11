module

public import Silmaril.Logic.HOL4.FromLem.Basic.Source
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
-- Expose the two match rows to kernel conversion.
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

@[expose] public section

/-! # HOL4 class comparisons after Lem's selected inline overrides -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Overrides

open Lem Elaboration
open Lem.Library.Basic (Op)
open scoped Lem.Shallow

/-- Selected declarations from Bool and Basic_classes, including an explicitly
undefined operation of the same scheme as the structural comparison. -/
def files := lem_files% ["bool.lem" =>
"val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end
declare hol      target_rep function not x = `~` x",
"basic_classes.lem" => "open import Bool
class ( Eq 'a )
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare hol      target_rep function unsafe_structural_equality = infix `=`
val unsafe_structural_inequality : forall 'a. 'a -> 'a -> bool
let unsafe_structural_inequality x y = not (unsafe_structural_equality x y)
declare hol      target_rep function unsafe_structural_inequality = infix `<>`
default_instance forall 'a. (Eq 'a)
  let (=) = unsafe_structural_equality
  let (<>) = unsafe_structural_inequality
end
let inline {hol;isabelle} (=)  = unsafe_structural_equality
let inline {hol;isabelle} (<>) = unsafe_structural_inequality
val defaultLess      : forall 'a. 'a -> 'a -> bool
declare hol      target_rep function defaultLess =",
"dispatch.lem" => "open import Basic_classes
val agrees : forall 'a. Eq 'a => 'a -> 'a -> bool
let agrees x y = x = y
val disagrees : forall 'a. Eq 'a => 'a -> 'a -> bool
let disagrees x y = x <> y"]

abbrev table := Lem.Library.Scalar.types .unit
attribute [local instance] table

variable (B : (D : Core.TypeModel) → Basis D) (q : @Sugar.Full table _ (B table).reference)

def policy := (Source.Checked.policy B).union ((Unavailable.rules .hol).union
  ((Lem.Library.Adapter.rules .hol .unit).union (Classes.Adapter.rules .hol) rfl) rfl) rfl

def logic : Adapter (Source.Checked.policy B) table := fun _ i =>
  Lem.Library.Basic.hooks (t := .hol) i.rules
    (some ⟨q.hom.comp i.primitives.hom, (includeThrough i.primitives q).agrees⟩)

def hooks : Hooks (some (policy B)) table :=
  let cs := (Lem.Library.Adapter.adapter .hol .unit).combine (Classes.Adapter.adapter .hol table 48) rfl
  ((logic B q).combine ((Unavailable.adapter .hol table).combine cs rfl) rfl).hooks

def linked := files.link (policy B) table (hooks B q) (by lem_rfl)

theorem linked_ok : linkSourcesWith (policy B) table (hooks B q) _ = .ok (linked B q) :=
  files.link_ok _

abbrev relation := Op.structural.scheme.body

/-- Two methods and the terminator form the elaborated Eq dictionary. -/
def qualified : Core.Scheme := ⟨1, .arr (.prod relation (.prod relation .bool)) relation⟩

def name (negated : Bool) := if negated then "disagrees" else "agrees"

def method (negated : Bool) :=
  (Shallow.value? (linked B q).development ["Dispatch", name negated] qualified).get (by
    cases negated <;> lem_rfl)

theorem method_key (negated : Bool) : (method B q negated).key = ["Dispatch", name negated] := by
  cases negated <;> lem_rfl

abbrev Method (A : HOL.Pointed) := A.carrier → A.carrier → Bool
abbrev Dict (A : HOL.Pointed) := Method A × Method A × Bool

def via (negated : Bool) (A : HOL.Pointed) (dict : Dict A) : Method A :=
  (method B q negated).apply (fun _ => A) dict

def lessKey : Key := ["Basic_classes", "defaultLess"]

theorem defaultLess_type :
    let ns := publicNames (linked B q).development.exports
    ((ns.resolve default lessKey).toOption.map fun k => (k.val, ns.unavailable k.val)) =
      some (lessKey, some Op.structural.scheme) := by lem_rfl

theorem defaultLess_vacant : (linked B q).development.world.vacant lessKey = true := by lem_rfl

def badClient := lem_files% ["use.lem" => "open import Basic_classes
let test (x : bool) = defaultLess x x"]

theorem defaultLess_rejected : (linkAfter (hooks B q) (linked B q).development badClient.val).isOk = false := by
  lem_rfl

variable (A : HOL.Pointed) (dict : Dict A)

/-- Convert the actual selected method to the already verified import,
with the dictionary and the quantifier map still abstract. -/
theorem agrees_eq : via B q false A dict = (Source.Checked.eqRef B q).apply (fun _ => A) := by
  lem_rfl

def notRef := (Shallow.value? (linked B q).development ["Bool", "not"] ⟨0, .arr .bool .bool⟩).get (by lem_rfl)

theorem not_eq (b : Bool) : (notRef B q).apply Fin.elim0 b = !b := by cases b <;> lem_rfl

theorem disagrees_eq (x y : A.carrier) :
    via B q true A dict x y = !(via B q false A dict x y) := by
  rw [← not_eq B q]
  lem_rfl

variable {O : TypeOps} {S : HOL4.Signature O}

def key (negated : Bool) : QName := ⟨"dispatch", name negated⟩

/-- The generated equation has no dictionary parameter. Negation in the
second definition is expanded as equality to false. -/
def declaration (negated : Bool) (fresh : S.lookup (key negated) = none) : Definition S where
  key := key negated
  external := by cases negated <;> decide
  fresh := fresh
  scheme := ⟨1, cmpTy (.var 0), by change ∀ i : Fin 1, i ∈ [0, 0]; decide⟩
  rhs := if negated then neT (.var 0) else eqT (.var 0)

def positive (O : TypeOps) : Definition (HOL4.Signature.empty O) := declaration false rfl

def negative (O : TypeOps) : Definition (positive O).target := declaration true rfl

end Silmaril.Logic.HOL4.FromLem.Basic.Overrides

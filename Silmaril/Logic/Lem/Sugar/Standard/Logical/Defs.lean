module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Sugar.Source.Names
import all Init.Data.List.Sort.Basic

/-! # Logical quantification through the standard file checker

The quantifier interpretation is an argument. The kernel certifies both
link steps with that argument still abstract. Only the subsequent value
proofs use its agreement with full universal quantification.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Standard.Logical
open scoped Silmaril.Logic.Lem.Shallow
open Core

/-! A relation may use different carriers in the two positions. The
outer binder receives its type only through the nested existential. -/

def query := lem_files% ["full.lem" =>
"let covers (r : 'a -> 'b -> bool) = forall x. exists y. r x y
let inside (p:nat -> bool) (f:nat -> bool) = forall (n IN {m | p m}). f n"]

def client := lem_files% ["client.lem" =>
"import Full
assert yes : Full.covers (fun (x:nat) (y:bool) -> y)
assert no : Full.covers (fun (x:nat) (y:bool) -> false)"]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : TypeModel) → Lem.Standard.Predicates D)

include ok in
theorem checked : (Lem.Standard.linkFiles t query.val (some q)).toOption.isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

def linked := query.standardWith t (some q) (checked t ok q)

def continued := client.resume (linked t ok q) (by rcases ok with rfl | rfl <;> lem_rfl)

def yes := Shallow.namedClaim (continued t ok q).development ["Client", "yes"]
  (by rcases ok with rfl | rfl <;> lem_rfl)
def no := Shallow.namedClaim (continued t ok q).development ["Client", "no"]
  (by rcases ok with rfl | rfl <;> lem_rfl)

def coversRef := (Shallow.value? (linked t ok q).development ["Full", "covers"]
  ⟨2, .arr (.arr (.param 0) (.arr (.param 1) .bool)) .bool⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def covers (A B : HOL.Pointed) : (A.carrier → B.carrier → Bool) → Bool :=
  (coversRef t ok q).apply (fun i => if i.val == 0 then A else B)

def insideRef := (Shallow.value? (linked t ok q).development ["Full", "inside"]
  ⟨0, .arr (.arr .nat .bool) (.arr (.arr .nat .bool) .bool)⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def inside : (Nat → Bool) → (Nat → Bool) → Bool := (insideRef t ok q).apply Fin.elim0

/-- A closed specialization of the two certified link steps. -/
noncomputable def classical := continued t ok Lem.Standard.fullPredicates

namespace Rows

/-- Only rows with flag `true` bind the two numbers. The third range
uses the first-class set bound by the second. -/
def query := lem_files% ["rows.lem" =>
"let graph (p:nat -> bool) (rows:list (bool * nat * nat)) =
  { (m,n) | forall ((true,a,b) MEM rows) (m IN {{a;b}}) (n IN m) | p n }
let bound (p:nat -> bool) (rows:list (bool * nat * nat)) =
  forall ((true,a,b) MEM rows) (m IN {{a;b}}) (n IN m). p n"]

include ok in
theorem checked : (Lem.Standard.linkFiles t query.val (some q)).toOption.isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

def linked := query.standardWith t (some q) (checked t ok q)

abbrev Row := Bool × Nat × Nat

/-- Extensional interpretation of a row, including repeated entries. -/
def two (a b x : Nat) : Bool := decide (x = a ∨ x = b)

def scheme (result : Ty 0) : Scheme :=
  ⟨0, .arr (.arr .nat .bool) (.arr (.list (.prod .bool (.prod .nat .nat))) result)⟩

def boundRef := (Shallow.value? (linked t ok q).development ["Rows", "bound"] (scheme .bool)).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def bound (p : Nat → Bool) (xs : List Row) : Bool :=
  (boundRef t ok q).apply Fin.elim0 p xs

def pairTy : Ty 0 := .prod (Sets.ty .nat) .nat

def graphRef := (Shallow.value? (linked t ok q).development ["Rows", "graph"] (scheme (Sets.ty pairTy))).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

/-- Unpack the outer set and supply the queried inner predicate at the nominal type. -/
def graph (p : Nat → Bool) (xs : List Row) (m : Nat → Bool) (n : Nat) : Bool :=
  let _ := (linked t ok q).prepared.types
  let k := (linked t ok q).prepared.sets
  let s := cast (Sets.carrier k Fin.elim0 pairTy) ((graphRef t ok q).apply Fin.elim0 p xs)
  s (cast (Sets.carrier k Fin.elim0 .nat).symm m, n)

end Rows

namespace Unused

/-- The unsigned declaration at line 98, including the trailing space.
The checker retains the type of y in the scheme. -/
def src := lem_files% ["basic_exprs.lem" => "let test58 = exists x y . x\x20"]

include ok in
theorem checked : (Lem.Standard.linkFiles t src.val (some q)).toOption.isSome := by
  rcases ok with rfl | rfl <;> lem_rfl

def linked := src.standardWith t (some q) (checked t ok q)
theorem linked_ok : Lem.Standard.linkSources t _ (some q) = .ok (linked t ok q) :=
  src.standardWith_ok (checked t ok q)

def test58 := (Shallow.value? (linked t ok q).development ["Basic_exprs", "test58"] ⟨1, .bool⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def holds (A : HOL.Pointed) : Bool := (test58 t ok q).apply (fun _ => A)

/-- Resume in a second named file. Both aliases inherit the hidden
parameter of the resolved declaration. -/
def client := lem_files% ["client.lem" => "import Basic_exprs
let use = Basic_exprs.test58
let another = use"]

def aliased := client.resume (linked t ok q) (by rcases ok with rfl | rfl <;> lem_rfl)

theorem aliased_ok : Lem.Standard.linkAfter (linked t ok q) _ = .ok (aliased t ok q) :=
  client.resume_ok (linked t ok q) (by rcases ok with rfl | rfl <;> lem_rfl)

def useRef := (Shallow.value? (aliased t ok q).development ["Client", "use"] ⟨1, .bool⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def another := (Shallow.value? (aliased t ok q).development ["Client", "another"] ⟨1, .bool⟩).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

end Unused

end Silmaril.Logic.Lem.Sugar.Standard.Logical

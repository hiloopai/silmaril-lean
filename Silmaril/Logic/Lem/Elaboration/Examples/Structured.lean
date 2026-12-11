module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Standard
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Standard
public import Silmaril.Logic.Lem.Numeric.Shallow.Targets
public import Silmaril.Logic.Lem.Shallow.Targets
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Original partial annotations under the HOL4 and Isabelle selections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Examples.Structured
open scoped Shallow
set_option maxRecDepth 32000

namespace Tuples

def input := lem_files% ["probe.lem" =>
  "let flat = ((true,false,true) : bool * _ * bool)
   let nested = ((true,(false,true)) : _ * (_ * _))"]

def project (isa : Bool) := input.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
abbrev carrier : Core.Ty 0 := .prod .bool (.prod .bool .bool)

def original (isa flat : Bool) :=
  (Classes.Grouping.Scoped.public? (project isa) ["Probe", if flat then "flat" else "nested"]
    ⟨[], carrier⟩ 16).get (by cases isa <;> cases flat <;> lem_rfl)

/-- Same ordinary value, distinct keys checked against all original operands. -/
theorem shape (isa flat : Bool) :
    (original isa flat).key.val = if flat then TupleShape.tuple [.bool, .bool, .bool] else carrier := by
  cases isa <;> cases flat <;> apply of_decide_eq_true <;> lem_rfl

theorem value (isa flat : Bool) : (original isa flat).denote Fin.elim0 = (true, false, true) := by
  rw [← (original isa flat).denotes]
  cases isa <;> cases flat <;> lem_rfl

def inferred := lem_files% ["poly.lem" => "let f x y = ((x,y,x) : _ * _ * _)"]

abbrev sig : Signature := ⟨["#0", "#1"],
  .arr (.param 0) (.arr (.param 1) (.prod (.param 0) (.prod (.param 1) (.param 0))))⟩

def polymorphic (isa : Bool) :=
  let b := inferred.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
  (Classes.Grouping.Scoped.public? b ["Poly", "f"] sig 16).get (by cases isa <;> lem_rfl)

theorem inferred_shape (isa : Bool) :
    (polymorphic isa).key.val = .arr (.param 0) (.arr (.param 1) (TupleShape.tuple [.param 0, .param 1, .param 0])) := by
  cases isa <;> apply of_decide_eq_true <;> lem_rfl

theorem inferred_value (isa : Bool) (δ : Core.TyEnv 2) (x : (δ 0).carrier) (y : (δ 1).carrier) :
    (polymorphic isa).denote δ x y = (x, y, x) := by
  rw [← (polymorphic isa).denotes]
  cases isa <;> lem_rfl

theorem tripleHOL4 (v : HOL4.FromLem.Family.Vocabulary 2) (stem : String)
    (δ : Core.TyEnv 2) (x : (δ 0).carrier) (y : (δ 1).carrier) :
    let a := polymorphic false
    a.saved.value.readHOL4 a.saved.available v stem δ x y = (x,y,x) := by
  intro a
  rw [Shallow.Value.readHOL4_eq, a.denotes]
  exact inferred_value false δ x y

theorem tripleIsabelle (δ : Core.TyEnv 2) (x : (δ 0).carrier) (y : (δ 1).carrier) :
    let a := polymorphic true
    a.saved.value.readIsabelle a.saved.available δ x y = (x,y,x) := by
  intro a
  rw [Shallow.Value.readIsabelle_eq, a.denotes]
  exact inferred_value true δ x y

end Tuples

namespace Vectors
open Numeric

def input := lem_files% ["probe.lem" =>
  "val copy : forall ''n. vector bool ''n -> vector bool ''n
   let copy (x : vector _ ''n) = (x : vector _ ''n)"]

def project (isa : Bool) := input.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

abbrev arg : Numeric.Ty 0 1 := .vector .bool (.var 0)
abbrev profile : FamilyProfile := ⟨0, 1, ⟨[], .arr arg arg⟩⟩
def copy (isa : Bool) :=
  (Shallow.family? (project isa).development ["Probe", "copy"] profile).get (by cases isa <;> lem_rfl)

theorem carriers (isa : Bool) : (project isa).development.world.types = Vector.types (project isa).prepared.types :=
  (project isa).development.files.extension.types_eq.trans (project isa).prepared.vectors.symm

/-- The exported family is compared to the identity, for every length. -/
def identity (F : Core.Fragment) : profile.scheme.Body F :=
  .lam (.leaf (a := arg) fun _ _ => .var 0)

private def checkedBody (F : Core.Fragment) : profile.scheme.Body F :=
  .convert (identity F) (fun _ _ => rfl)

variable {t : Surface.Target}
abbrev start (p : Standard.Prepared t) := World.start p.rules p.types
def ops (p : Standard.Prepared t) :=
  Numeric.Adapter.operations {p.numericPart with primitives := p.vectors.symm ▸ p.numericPart.primitives}
    (w := start p) rfl p.vectors.symm

private def installed (p : Standard.Prepared t) :=
  (start p).install (Numeric.Adapter.batch p.vectors.symm ((start p).dataIncludes rfl p.vectors.symm) (ops p).vec
    profile.scheme (checkedBody _) ["Probe", "copy"])

private theorem installed_eq (isa : Bool) :
    (project isa).development.world = installed (project isa).prepared := by cases isa <;> lem_rfl

private theorem realizes (p : Standard.Prepared t) (w : World) (eq : w = installed p)
    (hd : w.types = Vector.types p.types) :
    ∃ i : Numeric.Adapter.Realization ((start p).runtimeAt p.vectors.symm) profile.scheme (checkedBody _)
      (w.runtimeAt hd), w.familyAt ["Probe", "copy"] = some i.family := by
  subst w
  exact Numeric.Adapter.realizes_batch _ ((start p).dataIncludes rfl p.vectors.symm) (ops p).vec _ _ _ rfl

theorem value (isa : Bool) :
    (copy isa).atModel (carriers isa) = fun _ _ _ xs => xs := by
  have key : (copy isa).key = ["Probe", "copy"] := by cases isa <;> lem_rfl
  obtain ⟨i, h⟩ := realizes _ _ (installed_eq isa) (carriers isa)
  exact (copy isa).realized (carriers isa) i (key.symm ▸ h)

open Numeric.Source.Whole in
/-- With pinned imports, each installation agrees with the original source
operands at every admitted assignment. -/
theorem original (isa : Bool) :
    let b := project isa
    Standard.Denotation.Whole.Justified (alignment b.prepared) (meaning _ b.prepared.types)
      b.development Development.pinned := by
  obtain ⟨x, h⟩ := (reader (project isa).prepared).covers (project isa).development rfl
    (by cases isa <;> lem_rfl)
  exact justified _ _ x h

def vec (isa : Bool) :=
  let p := (project isa).prepared
  (project isa).development.files.extension.includes p.vectors.symm (ops p).vec

def data (isa : Bool) :=
  let p := (project isa).prepared
  (project isa).development.files.extension.includes p.vectors.symm
    ((start p).dataIncludes rfl p.vectors.symm)

theorem vectorHOL4 (v : HOL4.FromLem.Family.Vocabulary 0) :
    letI := Vector.types (project false).prepared.types
    ∀ ν ok, HOL4.FromLem.Family.family.holds ⟨_, (project false).development.world.runtimeAt (carriers false)⟩
      (HOL4.FromLem.Basic.comparison v (Indreln.Binders.global ((copy false).family.symbol ν ok))
        ((identity _).lower (data false).hom (vec false).hom ν ok)) :=
  ((copy false).family.hol4_equations_iff (data false) (vec false) (identity _) v).mpr (value false)

theorem vectorIsabelle :
    letI := Vector.types (project true).prepared.types
    ∀ ν ok, ToIsabelle.family.holds ⟨_, (project true).development.world.runtimeAt (carriers true)⟩
      (ToIsabelle.comparison (Indreln.Binders.global ((copy true).family.symbol ν ok))
        ((identity _).lower (data true).hom (vec true).hom ν ok)) :=
  ((copy true).family.isabelle_equations_iff (data true) (vec true) (identity _)).mpr (value true)

end Vectors

private def library := "
let f x y = ((x,y,x) : _ * _ * _)
let keepFlat (v : _ * _ * _) = v
let keepNested (v : _ * (_ * _)) = v
val middle : bool * bool * bool -> bool
let middle ((x,y,z) : bool * _ * bool) = y
val pick : forall ''n ''m. vector bool (''n + ''m) -> vector bool ''m
let pick [| (xs : vector _ ''n) (ys : vector _ ''m) |] = ys
val pass : forall 'a ''n. vector ('a * bool) ''n -> vector ('a * bool) ''n
let pass x = match x with (y : vector ('a * _) ''n) -> y end"

private def client := "open import Lib
assert yes : middle (keepFlat (f false true))
assert no : middle ((true,false,true) : _ * _ * _)
let tail = (pick : vector bool 3 -> vector bool 1)
assert last : (tail [|false;false;true|]).[0]"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let result := Standard.linkSources t [("lib.lem", library), ("use.lem", client)]
  result.toOption.map (fun d => d.development.claims.map Claim.run) == some [true, false, true]

-- An inferred parameter and its returned value retain the same
-- source boundaries across the import, even at the same Core type.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  let cases := ["middle (keepNested (true,(false,true)))", "middle (keepFlat (true,(false,true)))"]
  cases.all fun e =>
    !(Standard.linkSources t [("lib.lem", library), ("use.lem", "open import Lib assert no : " ++ e)]).isOk

private def bad := [
  "let v = (true,(false,true)) let f = (v : bool * _ * bool)",
  "let f = ((true,false,true) : _ * (_ * _))",
  "let f = ([(true,(false,true))] : list (_ * bool * _))",
  "let f = match (true,(false,true)) with (v : _ * _ * _) -> true end",
  "let f (x : 'a) = ((x,false,x) : 'a * _ * 'b)",
  "val f : forall ''n. vector bool ''n -> vector bool ''n let f x = (x : vector _ 0)",
  "val f : forall ''n. vector bool ''n -> vector bool ''n let f (x : vector _ (''n + 1)) = x",
  "val f : forall ''n ''m. vector bool ''n -> vector bool ''m -> vector bool ''n
   let f x y = match x with (v : vector _ ''m) -> v end",
  "val f : forall 'a ''n. vector ('a * bool) ''n -> vector ('a * bool) ''n
   let f x = (x : vector (_ * 'a) ''n)"]

#guard [Surface.Target.hol, .isabelle].all fun t => bad.all fun src =>
  (Surface.parseFileNamed "probe.lem" src).isOk && !(Standard.linkSources t [("probe.lem", src)]).isOk

end Silmaril.Logic.Lem.Elaboration.Examples.Structured

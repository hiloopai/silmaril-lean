module

public import Silmaril.Logic.Lem.Standard.Opaque.BasicTypedefs
public import Silmaril.Logic.Lem.Shallow.Targets
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Recovering the two fields of an abstract pair

From rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd,
tests/ident_backend/basic_typedefs.lem:31–33 and 51. This small
example keeps the dependent portion of the mixed group and adds a client.
See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Opaque.BasicTypedefs
open scoped Shallow
open Core Elaboration
set_option maxRecDepth 50000
set_option Elab.async false

def sample := lem_files% [
  "basic_typedefs.lem" => "type t24
and t25 'a = t24 * 'a
and t26 = C17 of t25 t24
type t22 and t23",
  "use.lem" => "open import Basic_typedefs
val trip : t24 * t24 -> t24 * t24
let trip p = match C17 p with C17 q -> q end"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

variable (isa : Bool) (A B C : HOL.Pointed)

def ready := (Shallow.success (Standard.Opaque.prepare (target isa) sample.val (clients A B C))
  (by cases isa <;> lem_rfl)).val

def linked := sample.link (ready isa A B C).val.rules (ready isa A B C).val.types
  (hooks _ _ (ready isa A B C).property (ready isa A B C).val.hooks) (by cases isa <;> lem_rfl)

def ref := (Shallow.value? (linked isa A B C).development ["Use", "trip"] trip).get
  (by cases isa <;> lem_rfl)

theorem linked_ok :
    linkSourcesWith _ _ (hooks _ _ (ready isa A B C).property (ready isa A B C).val.hooks) _ =
      .ok (linked isa A B C) := sample.link_ok _

theorem published_types :
    published (clients A B C) (linked isa A B C).development.exports := by cases isa <;> lem_rfl

-- Convert the saved Core term to the generated constructor and selector.
-- The compiler also uses the first row as the unreachable fallback.
open Datatype

private def first {k : Nat} (e : k = 1) : Fin k := ⟨0, e ▸ Nat.zero_lt_one⟩

private def one {k} (e : k = 1) (a : Fin k → Type) (v : a (first e))
    (i : Fin k) : a i := by
  subst k; exact Core.consArg v (fun j => j.elim0) i

private theorem one_at {k} (e : k = 1) (a : Fin k → Type) (v : a (first e)) :
    one e a v (first e) = v := by subst k; rfl

private theorem invert {D : TypeModel} {T : Datatype.Adapter.Schema}
    (law : T.group.Realizes D) (i : T.header.Index) (tag : T.group.Tag i)
    (ν : Sizes T.header.lengths) (δ : TyEnv T.header.params)
    (k : (T.group.layout i tag).arity = 1) {X : Type}
    (e : Val δ (T.group.args ν i tag (first k)) = X) (v : X) :
    let t := law.make ν δ i tag (one k _ (cast e.symm v))
    let q := cast e (law.select ν δ i tag t (first k))
    (if (if law.test ν δ i tag t then true else false) then q else q) = v := by
  simp [one_at]

private abbrev plan := (ready isa A B C).val.groups
private def group := (plan isa A B C).families[1]'(by cases isa <;> exact of_decide_eq_true (by lem_rfl))
private theorem law : (group isa A B C).schema.group.Realizes (plan isa A B C).types :=
  (plan isa A B C).realizes (group isa A B C) (List.getElem_mem _)

attribute [irreducible] group
private abbrev idx : (group isa A B C).schema.header.Index :=
  ⟨0, by cases isa <;> exact of_decide_eq_true (by lem_rfl)⟩
private abbrev tag : (group isa A B C).schema.group.Tag (idx isa A B C) :=
  ⟨0, by cases isa <;> exact of_decide_eq_true (by lem_rfl)⟩
private abbrev δ : TyEnv (group isa A B C).schema.header.params := fun _ => ⟨Bool, false⟩

private theorem arity :
    ((group isa A B C).schema.group.layout (idx isa A B C) (tag isa A B C)).arity = 1 := by
  cases isa <;> lem_rfl

private theorem payload :
    @Val _ (plan isa A B C).types (δ isa A B C) ((group isa A B C).schema.group.args
      Datatype.Adapter.anchor (idx isa A B C) (tag isa A B C) (first (arity isa A B C))) =
      (C.carrier × C.carrier) := by cases isa <;> lem_rfl

/-- For every interpretation of the opaque heads, the public function
in the parsed client returns both components in order. -/
theorem roundTrip (x y : C.carrier) :
    readPair (ready isa A B C).property ((ref isa A B C).apply Fin.elim0) (x, y) = (x, y) := by
  refine Eq.trans ?_ (invert (law isa A B C) (idx isa A B C) (tag isa A B C)
    Datatype.Adapter.anchor (δ isa A B C) (arity isa A B C) (payload isa A B C) (x, y))
  cases isa <;> lem_rfl

theorem saved : ((linked isa A B C).development.world.bodyAt (ref isa A B C).key).isSome := by
  cases isa <;> lem_rfl

/-- Both induced target readings of the checked client obey the same equation. -/
theorem roundTrip_targets (V : HOL4.FromLem.Family.Vocabulary 0) (x y : C.carrier) :
    readPair (ready isa A B C).property
      ((ref isa A B C).readHOL4 (saved isa A B C) V "trip" Fin.elim0) (x, y) = (x, y) ∧
    readPair (ready isa A B C).property
      ((ref isa A B C).readIsabelle (saved isa A B C) Fin.elim0) (x, y) = (x, y) := by
  rw [Shallow.Value.readHOL4_eq, Shallow.Value.readIsabelle_eq]
  exact ⟨roundTrip isa A B C x y, roundTrip isa A B C x y⟩

end Silmaril.Logic.Lem.Standard.Opaque.BasicTypedefs

module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Client
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Elaborate Vine clients at the original and regular linked types -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Programs
open Core Shallow Datatype.Indexed.Ground.Client
open Variant.Indexed.Example (g)
set_option maxRecDepth 30000
attribute [local irreducible] g d Variant.Indexed.Example.d checked resolved

abbrev sw := original.development.world
abbrev tw := d.development.world
abbrev types := Types sw.types tw.types
abbrev grp := checked.fields.group
abbrev v : plan.header.Index := ⟨0, by decide +kernel⟩
abbrev k : plan.header.Index := ⟨1, by decide +kernel⟩
abbrev leaf : grp.Tag v := ⟨0, by decide +kernel⟩
abbrev rise : grp.Tag v := ⟨1, by decide +kernel⟩
abbrev load : grp.Tag k := ⟨0, by decide +kernel⟩
abbrev ret : grp.Tag k := ⟨1, by decide +kernel⟩
theorem unary (i : plan.header.Index) (c : grp.Tag i) : (grp.layout i c).arity = 1 := by decide +kernel +revert
abbrev slot {i : plan.header.Index} (c : grp.Tag i) : grp.Slot i c := Variant.Indexed.Example.Vine.z (unary i c)

abbrev S := Variant.Indexed.Example.exports.layout
abbrev R := exports.layout
noncomputable def vine := object same S R v
noncomputable def knot := object same S R k
noncomputable def arg {i : plan.header.Index} (c : grp.Tag i) := field same S R i c (slot c)

theorem leafType : arg leaf = .bool := by lem_rfl
theorem loadType : arg load = Types.prod .bool .bool := by lem_rfl
theorem riseType : arg rise = Types.prod .bool knot := by unfold arg; rw [field_eq]; lem_rfl
theorem backType : arg ret = vine.list := by unfold arg; rw [field_eq]; lem_rfl

abbrev scopes := Context sw.types tw.types
abbrev code {n} := Program (d := n) sw.runtime tw.runtime
abbrev lib := Recursion.Ranked.library sw (by rw [original.development.files.extension.rules_eq]; rfl)
abbrev reg := Recursion.Ranked.library tw (by rw [d.development.files.extension.rules_eq]; rfl)

variable {n : Nat} {Γ : scopes n} {i : plan.header.Index} {a b : types}
abbrev named (c : grp.Tag i) (x : String) :=
  (g.schema.group.body (plan.origin i)).constructorName (plan.tags g.schema.group i c) = some x

noncomputable def inject (c : grp.Tag i) {x : String} (pub : named c x) (eq : arg c = a) (y : code Γ a) :
    code Γ (object same S R i) :=
  Standard.Variant.Indexed.Ground.named checked i c pub original d Variant.Indexed.Example.exports exports same
    (Variant.Indexed.Example.Vine.one (unary i c) _ (cast (congrArg (code Γ) eq.symm) y))

noncomputable def inspect (c : grp.Tag i) (eq : arg c = a)
    (x : code Γ (object same S R i)) (yes : code Γ (a.arr b)) (no : code Γ b) : code Γ b :=
  caseField same S R i c (Standard.Variant.Indexed.imports original S) (Regular.imports d R)
    lib reg x (slot c) (cast (congrArg (fun t => code Γ (Types.arr t b)) eq.symm) yes) no

theorem names : named leaf "Leaf" ∧ named rise "Rise" ∧ named load "Load" ∧ named ret "Back" :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl⟩

noncomputable def bud (x : code Γ .bool) : code Γ vine :=
  inject rise names.2.1 riseType (Program.pair lib reg (.bool false)
    (inject load names.2.2.1 loadType (Program.pair lib reg (.bool true) x)))

noncomputable def fallen (flag : code Γ .bool) (xs : code Γ vine.list) : code Γ vine :=
  inject rise names.2.1 riseType (Program.pair lib reg flag (inject ret names.2.2.2 backType xs))

noncomputable def read (x : code Γ vine) : code Γ .bool :=
  inspect rise riseType x (.lam (inspect load loadType (Program.snd lib reg (.var 0))
    (.lam (Program.snd lib reg (.var 0))) (.bool false))) (.bool false)

noncomputable def hit : code .empty .bool := read (bud (.bool true))
noncomputable def miss : code .empty .bool :=
  read (fallen (.bool true) (Program.cons lib reg (inject leaf names.1 leafType (.bool true)) (Program.nil lib reg vine)))

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Programs

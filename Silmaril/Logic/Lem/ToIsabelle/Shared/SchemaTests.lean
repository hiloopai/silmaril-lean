module

import Silmaril.Logic.Lem.ToIsabelle.Shared.Thms
import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.ToHOL.Shared.Thms
meta import Lean.Util.CollectAxioms

/-! # Shared schemas for an installed datatype and its linked clients -/

namespace Silmaril.Logic.Lem.ToIsabelle.Shared.SchemaTests
open Core Lem.ToHOL.Shared
open scoped Shallow
set_option maxRecDepth 30000

private def files := lem_files% [
  "box.lem" => "type box 'a = Wrap of 'a
val inside : forall 'a. box 'a -> 'a
let inside b = match b with Wrap x -> x end
let accept x = true
lemma every : forall y. (inside (Wrap accept)) y
assert yes : inside (Wrap true)
assert no : inside (Wrap false)"]

private def project := lem_standard% files .isabelle
private abbrev b := project.development
private def every := Goal.ofNamed b (lem_goal% b ["Box", "every"])
private def yes := Goal.ofNamed b (lem_goal% b ["Box", "yes"])
private def no := Goal.ofNamed b (lem_goal% b ["Box", "no"])

open Datatype Adapter ToIsabelle.Variant.Indexed.Uniform
private abbrev prep := project.prepared.groups
private def family := prep.families[0]'(by decide +kernel)
private theorem law : family.schema.group.Realizes prep.types := prep.realizes _ (List.getElem_mem _)

attribute [local irreducible] family
private abbrev box : family.schema.header.Index := ⟨0, by decide +kernel⟩
private abbrev tag : family.schema.group.Tag box := ⟨0, by decide +kernel⟩
private def wrap (a : HOL.Pointed) :
    Unary (.regular law) box (Adapter.anchor, fun _ => a) a.carrier :=
  ⟨tag, by lem_rfl, by lem_rfl⟩

section
variable {D : TypeModel} {H : Header} {G : Group H}
  {h : Adapter.Interpretation G D} {i : H.Index} {q : Datatype.Indexed.Instance (h.head i)}
  {A : Type} (c : Unary h i q A)

-- The checked single-clause match repeats its last branch as the fallback.
-- Only a constructor hit is needed here.
private def unpack (x : A) : A :=
  let t := c.make x
  if (if c.hit t then true else false) then c.get t else c.get t

private theorem unpack_eq (x : A) : unpack c x = x := by
  simp [unpack, (c.match_iff _ x).mp rfl]
end

private abbrev bit : HOL.Pointed := ⟨Bool, false⟩
private abbrev R := Development.runtime b.world

private theorem yes_holds : yes.val.sentence.holds R := by
  intro δ ρ
  lem_show unpack (wrap bit) true = true
  exact unpack_eq _ _

private theorem every_holds : every.val.sentence.holds R := by
  lem_show ∀ (δ : TyEnv 1) (ρ : Fin 1 → (δ 0).carrier),
    unpack (wrap (arrCarrier (δ 0) bit)) (fun _ => true) (ρ 0) = true
  intro δ ρ
  exact congrFun (unpack_eq (wrap (arrCarrier (δ 0) bit)) (fun _ => true)) (ρ 0)

private theorem no_fails : ¬no.val.sentence.holds R := by
  lem_show ¬∀ (δ : TyEnv 0) (_ : @Env 0 0 b.world.types δ Fin.elim0), unpack (wrap bit) false = true
  exact fun h => Bool.false_ne_true ((unpack_eq (wrap bit) false).symm.trans (h Fin.elim0 (fun i => i.elim0)))

private theorem checked : Standard.linkSources .isabelle _ = .ok project := files.standard_ok _
private theorem jobs : Development.installs b.files.extension = true ∧
    (collect b).equations.map Prod.fst = [["Box", "inside"], ["Box", "accept"]] ∧
    b.obligations = [every.val, yes.val, no.val] := by
  refine ⟨?_, ?_, ?_⟩ <;> lem_rfl

-- Specialize the original checked equation at the two types used by the goals.
private def inside := ((collect b).equations.map Prod.snd)[0]'(by decide +kernel)
private theorem first : inside ∈ (collect b).equations.map Prod.snd := List.getElem_mem _
private def original : Site b := ⟨inside, List.mem_append_left _ first⟩
private def specialize (a : Ty 1) : Entry b.world.frag :=
  ⟨1, inside.2.instantiate (fun _ => a)⟩

private def extras := [specialize .bool, specialize (.arr (.param 0) .bool)]
private def xs := entries b ++ extras
private theorem included : entries b ⊆ xs := fun _ h => List.mem_append_left _ h
private theorem widths : xs.map Sigma.fst = [1, 1, 1, 0, 0, 1, 1] := by lem_rfl
private theorem width : Lem.ToHOL.Shared.Schema.width xs = 1 := by lem_rfl

private def extra (r : Entry b.world.frag) (h : r ∈ extras) : {i // i ∈ xs} :=
  ⟨r, List.mem_append_right _ h⟩
private def atBool := extra (specialize .bool) (List.mem_cons_self ..)
private def atFn := extra (specialize (.arr (.param 0) .bool)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

open Lem.ToHOL.Shared.Schema (goal)
private def headRef (i : {i // i ∈ xs}) := (Lem.ToHOL.Shared.Schema.row xs i).refs.head?

private theorem shared :
    headRef atBool = headRef (goal included yes) ∧ headRef atBool = headRef (goal included no) ∧
    headRef atFn = headRef (goal included every) ∧ (headRef atFn).isSome ∧ (headRef atBool).isSome := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> lem_rfl

attribute [local irreducible] project xs

open Development (adaptedModel pinned fixed)
open Development.Target (permitted)
open Standard.VerifiedTargets (Imports includeImports restore restore_reduct)
private def I := R.reduct (includeImports b.files.extension)
private theorem recover : restore b.files.extension I = R := restore_reduct _ (adaptedModel b).property
private theorem allowed : permitted pinned b.files.extension (fixed _) I :=
  (Development.Target.permitted_iff _ _ _ I).mpr (recover.symm ▸ (adaptedModel b).property)

private def E : Set {i // i ∈ xs} := {atBool, atFn}
private theorem instances (J : Core.Interpretation (Imports b.files.extension)) :
    ∀ i ∈ E, Lem.ToHOL.family.holds (restore b.files.extension J) i.val.2.source := by
  have h := law_holds b J original first
  rintro i (rfl | rfl) <;> exact inside.2.instance_of_holds _ _ h

noncomputable section
open Classical
private abbrev Native := ToIsabelle.Shared.Schema.room.{0} xs
private abbrev D :=
  Isabelle.HOL.translate '' (Lem.ToHOL.Shared.Schema.equations included ∪ Lem.ToHOL.Shared.Schema.sequent xs '' E)
private abbrev conclude (q : Goal b) := ToIsabelle.Shared.Schema.judgment xs (goal included q)

private theorem witness :
    ∃ J, permitted pinned b.files.extension (fixed _) J ∧
      (∀ δ, ToIsabelle.Shared.Schema.project J δ ∈ Native.modelsOf D) ∧
      (∀ δ, Native.Sat (ToIsabelle.Shared.Schema.project J δ) (conclude every)) ∧
      (∀ δ, Native.Sat (ToIsabelle.Shared.Schema.project J δ) (conclude yes)) ∧
      ∃ δ, ¬Native.Sat (ToIsabelle.Shared.Schema.project J δ) (conclude no) := by
  have test (q : Goal b) := ToIsabelle.Shared.Schema.goal_iff included I q
  rw [recover] at test
  exact ⟨I, allowed, (ToIsabelle.Shared.Schema.models_iff included I E).mpr (instances I),
    (test every).mpr every_holds, (test yes).mpr yes_holds, not_forall.mp (mt (test no).mp no_fails)⟩

end

-- Keep the initial vocabulary (including the guard and selector), but
-- let the installed constructor always wrap the default argument.
private def ignoreArg {n} (T : TypeModel) (δ : TyEnv n) : (a : Ty n) → Val δ a → Val δ a
  | .arr d _, f => fun _ => f (d.denote δ).point
  | _, x => x

private def change {u v} (e : Elaboration.Extension u v)
    (M : Core.Interpretation v.frag) : Core.Interpretation v.frag :=
  letI := M.types
  ⟨M.types, fun s c δ =>
    if mark e (fun _ _ => true) s c then M.terms s c δ
    else ignoreArg M.types δ s.body (M.terms s c δ)⟩

private theorem change_initial {u v} (e : Elaboration.Extension u v) (M : Core.Interpretation v.frag) :
    (change e M).reduct e.hom = M.reduct e.hom := by
  apply congrArg (Core.Interpretation.mk M.types)
  funext s c δ
  exact ite_eq_left (mark_old e (fun _ _ => true) s c)

private def broken := (change b.files.extension R).reduct (includeImports b.files.extension)

private theorem lost : ¬yes.val.sentence.holds (restore b.files.extension broken) := by
  lem_show ¬no.val.sentence.holds R
  exact no_fails

private theorem rejected : ¬permitted pinned b.files.extension (fixed _) broken := by
  intro h
  have h' : restore b.files.extension broken ∈ (Development.adapted b).contract.admitted :=
    (Development.Target.permitted_iff _ _ _ _).mp h
  exact lost ((Development.adapted_sentence b _).mpr yes_holds ⟨_, h'⟩ (fun _ hx => hx.elim))

private theorem initial_unaffected :
    (restore b.files.extension broken).reduct b.files.extension.hom =
      (restore b.files.extension I).reduct b.files.extension.hom :=
  (restore_initial _ _).trans ((change_initial b.files.extension R).trans (restore_initial _ _).symm)

private theorem install_rejected : ¬Development.Target.installations pinned b.files.extension
    (restore b.files.extension broken) :=
  fun h => rejected ⟨initial_unaffected.symm ▸ allowed.1, h⟩

noncomputable section
open Classical

-- Even all the ordinary instances in this schedule leave the constructor unconstrained.
private theorem countermodel : ¬Native.Entails D (conclude yes) := by
  intro h; apply lost
  exact (ToIsabelle.Shared.Schema.goal_iff included broken yes).mp fun δ =>
    h _ ((ToIsabelle.Shared.Schema.models_iff included broken E).mpr (instances broken) δ)

-- In the admitted room no such constructor is allowed.
private theorem entailed :
    ((Development.Target.plain ToIsabelle.comorphism).room (Development.adapted b)).Entails ∅
      (ToIsabelle.Shared.Schema.assertion (F := b.world.frag) xs (goal included yes)) :=
  (ToIsabelle.Shared.Schema.adapted_iff b included yes).mpr yes_holds

end

run_cmd do
  for n in [``checked, ``jobs, ``widths, ``width, ``shared, ``allowed, ``instances, ``witness,
    ``initial_unaffected, ``install_rejected, ``countermodel, ``entailed, ``restore_initial, ``nonempty_iff,
    ``Lem.ToHOL.Shared.Row.at_instantiate, ``Lem.ToHOL.Shared.Schema.all_iff, ``Lem.ToHOL.Shared.Schema.at_model,
    ``Lem.ToHOL.Shared.Schema.admitted_iff, ``Lem.ToHOL.Shared.Schema.solves,
    ``Lem.ToHOL.Shared.Schema.borrow, ``Lem.ToHOL.Shared.Schema.room_entails_iff,
    ``ToIsabelle.Shared.Schema.holds_iff, ``ToIsabelle.Shared.Schema.at_model, ``ToIsabelle.Shared.Schema.models_iff,
    ``ToIsabelle.Shared.Schema.admitted_iff, ``ToIsabelle.Shared.Schema.entails_iff,
    ``ToIsabelle.Shared.Schema.room_entails_iff, ``ToIsabelle.Shared.Schema.borrow] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {n}"

end Silmaril.Logic.Lem.ToIsabelle.Shared.SchemaTests

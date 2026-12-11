module

public import Silmaril.Logic.Lem.Library.Collections.Client.Choice.Source
import all Silmaril.Logic.Lem.Library.Collections.Client.Choice.Source
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Predicates

/-! # Check the original statements and eliminate the off-domain choice -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Choice.Proofs
open Core Elaboration Client.Proofs
open scoped Shallow
set_option maxRecDepth 60000
variable (isa : Bool)
noncomputable section

private abbrev X : Ty 1 := .param 0
private def ctx (T : Ty 1) := (show Ctx 1 1 from fun _ => T).push .bool

private def off {D : TypeModel} : Op.choose.Value D := fun (δ : TyEnv 1) _ => (δ 0).point
-- The two inputs of choose_sing are dictionaries. Its element is
-- bound inside the sentence. Retain the exact inferred context.
private def singCtx? : Option (Ctx 1 2) := do
  let some q := (linked isa).development.obligation? ["Set_extra", "choose_sing"] | none
  match q.body.sentence with
  | ⟨1,2,Γ,_⟩ => some Γ
  | _ => none
private def singCtx := (singCtx? isa).get (by cases isa <;> lem_rfl)

open Classical in
private def sing {D : TypeModel} (h : Carriers D) (off : Op.choose.Value D) (Γ : Ctx 1 2) : Prop :=
  ∀ (δ : TyEnv 1) (_ : @Env 1 2 D δ Γ),
    decide (∀ x : (δ 0).carrier, eqAll (h.choose off δ ((h.pred δ X).symm (single x))) x = true) = true

private def bools := lem_standard% booleans .hol with Standard.fullPredicates
private def neg : Bool → Bool := lem_at% (lem_export% bools.development ["Bool","not"] ⟨0, .arr .bool .bool⟩) []
private def imp : Bool → Bool → Bool :=
  lem_at% (lem_export% bools.development ["Bool","-->"] ⟨0, .arr .bool (.arr .bool .bool)⟩) []
private def mem {D : TypeModel} (h : Carriers D) (off : Op.choose.Value D) : Prop :=
  ∀ (δ : TyEnv 1) (ρ : @Env 1 2 D δ (ctx (set X))),
    let s := ρ 1
    let p := h.pred δ X s
    imp (neg (eqAll p (fun _ => false))) (p (h.choose off δ s)) = true

attribute [local irreducible] linked prepared

private theorem sing_valid {D : TypeModel} (h : Carriers D) (off : Op.choose.Value D)
    (Γ : Ctx 1 2) : sing h off Γ := by
  classical
  intro δ _
  apply decide_eq_true
  intro x
  let s := (h.pred δ X).symm (single x)
  have hs : h.elts δ X s = {x} := by
    rw [Carriers.elts, show h.pred δ X s = single x from Equiv.apply_symm_apply ..]
    exact only_one x
  apply (eqAll_iff _ _).mpr
  have hm := h.choose_mem δ s off (hs.symm ▸ Set.singleton_nonempty x)
  rw [hs] at hm
  exact hm

private theorem cond (a b : Bool) : imp (neg a) b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide +kernel

private theorem mem_valid {D : TypeModel} (h : Carriers D) (off : Op.choose.Value D) : mem h off := by
  intro δ ρ
  let s : @Val _ D δ (set X) := ρ 1
  apply (cond _ _).mpr
  by_cases ne : (h.elts δ X s).Nonempty
  · exact .inr (h.choose_mem δ s off ne)
  left
  apply (eqAll_iff _ _).mpr
  funext y
  exact Bool.eq_false_iff.mpr (fun hit => ne ⟨y, hit⟩)

private def emptyStmt (D : TypeModel) (α : Type) : Prop :=
  ∀ (δ : TyEnv 0) (_ : @Env 0 0 D δ Fin.elim0), eqAll (fun _ : α => false) (fun _ => false) = true

private theorem empty_valid (D : TypeModel) (α : Type) : emptyStmt D α :=
  fun _ _ => (eqAll_iff _ _).mpr rfl

private theorem view :
    let p := (linked isa).prepared
    let e := emptyStmt p.types
    views isa = sites (e Bool) (e Nat) (e (List Nat)) (e (Nat → Bool))
      (sing p.carriers off (singCtx isa)) (mem p.carriers off) := by
  cases isa <;> lem_rfl

theorem proved : views isa = sites True True True True True True := by
  rw [view]
  simp [empty_valid, sing_valid, mem_valid]

theorem lookup {k : Key} (h : k ∈ keys) :
    Shallow.proposition? (linked isa).development k = some True := by
  rw [Shallow.views_lookup (fun _ => true) (fun _ _ => rfl), ← views, proved]
  simp [keys, sites] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end
end Silmaril.Logic.Lem.Library.Collections.Client.Choice.Proofs

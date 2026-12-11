module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Polymorphic

/-! # The polymorphic laws with every residual dictionary quantified -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Proofs
open Core Elaboration Literals
open Indreln.Source.Adapter (maybeTy)
variable {w : World} (i : Input w) {n d : Nat} {Γ : Ctx n d} {a : Ty n}

theorem expose_value {D : TypeModel} (e : w.types = D) (g : Term w.frag Γ a) (δ : TyEnv n)
    (ρ : @Env _ _ D δ Γ) :
    (exposeMethod w g).eval (w.runtimeAt e) δ ρ = g.eval (w.runtimeAt e) δ ρ := by
  cases e
  let _ := w.types
  change (exposeMethod w g).eval w.runtime δ ρ = g.eval w.runtime δ ρ
  simp only [exposeMethod, Directives.Inline.eval_rules _ _ _ (Recursion.Ranked.saved_agrees w)]

theorem success (o : Options i) (u : MaybeValue o) (miss : Closed w .bool) (v : Bool)
    (hv : u.out = some v) : i.v (findBranch o u.term miss) = v := by
  let _ := types i.base
  have eq := found o Fin.elim0 (Recursion.emptyEnv _) .bool v
  simp only [Input.v, Term.value, findBranch, Sugar.eval_branch, Term.eval]
  have h : u.term.eval i.model Fin.elim0 (Recursion.emptyEnv _) = pack o .bool Fin.elim0 (some v) :=
    u.law.trans (congrArg _ hv)
  erw [Sugar.eval_branch i.L]
  simp only [Term.eval]
  change (if (if (show Bool from i.v (isJust o .bool) (i.v u.term)) then true else false) then
    (show Bool from i.v (payload o .bool) (i.v u.term)) else (show Bool from i.v miss)) = v
  change i.v u.term = _ at h
  change i.v (isJust o .bool) _ = true ∧ i.v (payload o .bool) _ = v at eq
  erw [h, eq.1, eq.2]
  rfl

theorem lookup_empty (o : Options i) (l : Slot i .lookup) (z : Slot i .mapEmpty)
    (eq : Comparison i lookupCtx (maybeTy V)) :
    (lookupEmpty i o l z eq).holds (Development.runtime w) := by
  let _ := types i.base
  apply (transfer i.same _).mpr
  intro δ ρ
  change TyEnv 2 at δ
  change Env δ lookupCtx at ρ
  apply (eq.law δ ρ _ _).mpr
  simp only [Term.eval]
  erw [read_lookup o, empty_eval, absent]
  rfl

private theorem insert_if {A B C : Type} [DecidableEq A] (enc : Option B → C)
    (k j : A) (v : B) (m : Map.Table A B) (same : Bool) (eq : same = true ↔ k = j) :
    enc (Map.insert j v m k) = if same then enc (some v) else enc (m k) := by
  by_cases h : k = j <;> simp [Map.insert, eq, h]

private theorem insert_mem {A B : Type} [DecidableEq A] (k j : A) (v : B) (m : Map.Table A B) :
    (Map.insert j v m k).isSome = true ↔ k = j ∨ (m k).isSome = true := by
  simp only [Map.insert, Function.update_apply]
  split <;> simp_all

theorem lookup_insert (o : Options i) (l : Slot i .lookup) (s : Slot i .mapInsert)
    (eq : Comparison i (insertCtx (dict V)) (maybeTy V)) (Q : Full i) :
    (lookupInsert i o l s eq Q).holds (Development.runtime w) := by
  classical
  let _ := types i.base
  apply (transfer i.same _).mpr
  intro δ ρ
  change TyEnv 2 at δ
  change Env δ (insertCtx (dict V)) at ρ
  apply (eq.law δ ρ _ _).mpr
  erw [Sugar.eval_branch i.L]
  simp only [Term.eval]
  erw [read_lookup o, insert_eval, present]
  exact insert_if (pack o V δ) (ρ 3) (ρ 4) (ρ 5) (ρ 6) _
    (Sugar.eval_singleton i.L δ ρ (.full Q) (.var 3) (ρ 4))

theorem member_empty (s : Slot i .member) (r : Slot i .domain) (z : Slot i .mapEmpty) :
    (memberEmpty i s r z).holds (Development.runtime w) := by
  let _ := types i.base
  apply (transfer i.same _).mpr
  intro δ ρ
  change TyEnv 2 at δ
  change Env δ memberCtx at ρ
  apply (Sugar.eval_neg i.L δ ρ _).mpr
  simp only [Term.eval]
  erw [member_eval, domain_eval, empty_eval]
  exact Bool.noConfusion

theorem member_insert (s : Slot i .member) (r : Slot i .domain) (x : Slot i .mapInsert)
    (eq : Comparison i (insertCtx .bool) .bool) (Q : Full i) :
    (memberInsert i s r x eq Q).holds (Development.runtime w) := by
  classical
  let _ := types i.base
  apply (transfer i.same _).mpr
  intro δ ρ
  change TyEnv 2 at δ
  change Env δ (insertCtx .bool) at ρ
  apply (eq.law δ ρ _ _).mpr
  apply Bool.eq_iff_iff.mpr
  simp only [Term.eval]
  erw [Sugar.eval_binary i.L]
  dsimp only [Sugar.Connective.holds]
  erw [member_eval, domain_eval, insert_eval, Sugar.eval_singleton i.L]
  exact insert_mem (ρ 3) (ρ 4) (ρ 5) (ρ 6)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Proofs

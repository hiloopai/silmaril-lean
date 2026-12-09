module

public import Silmaril.Cerberus.Bmc.Cat.Program.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

public section

namespace Silmaril.Cerberus.Bmc.Cat.Proofs

theorem set_eval_iff {n : Nat} (s : SetExpr) (η : Env n) (a : Fin n) :
    s.eval η a = true ↔ s.denote η a := by
  induction s <;> simp [SetExpr.eval, SetExpr.denote, Bool.eq_false_iff, *]

theorem simple_eval_iff {n : Nat} {α : Type} (e : SimpleExpr α) (η : Env n)
    (ρ : α → Matrix n) (a b : Fin n) :
    (e.eval η ρ).Holds a b ↔ e.denote η (fun x => (ρ x).Holds) a b := by
  induction e generalizing a b <;>
    simp [SimpleExpr.eval, SimpleExpr.denote, Matrix.Holds, set_eval_iff, and_assoc, Bool.eq_false_iff, *]

theorem guarded_eval_iff {n : Nat} {α : Type} (e : SimpleExpr α) (η : Env n)
    (ρ : α → Matrix n) (a b : Fin n) :
    ((e.eval η ρ).guard η.active).Holds a b ↔
      η.guarded (e.denote η (fun x => (ρ x).Holds)) a b := by
  simp [Matrix.guard, Matrix.Holds, Env.guarded, and_assoc, ← simple_eval_iff]

private theorem guarded_eval_eq {n : Nat} {α : Type} (e : SimpleExpr α) (η : Env n)
    (ρ : α → Matrix n) :
    ((e.eval η ρ).guard η.active).Holds = η.guarded (e.denote η (fun x => (ρ x).Holds)) :=
  funext fun a => funext fun b => propext (guarded_eval_iff e η ρ a b)

theorem expr_eval_iff {n : Nat} {α : Type} (e : Expr α) (η : Env n) (ρ : α → Matrix n)
    (a b : Fin n) : (e.eval η ρ).Holds a b ↔ e.denote η (fun x => (ρ x).Holds) a b := by
  cases e with
  | simple e => exact guarded_eval_iff e η ρ a b
  | plus e => rw [Expr.eval, Matrix.plus_iff, guarded_eval_eq]; rfl
  | star e =>
    change ((η.active a && decide (a = b)) || ((e.eval η ρ).guard η.active).plus a b) = true ↔ _
    rw [Bool.or_eq_true]
    change (_ ∨ (((e.eval η ρ).guard η.active).plus).Holds a b) ↔ _
    rw [Matrix.plus_iff, guarded_eval_eq]
    simp [Expr.denote]

theorem binding_eval_iff {n : Nat} {α : Type} (e : Expr α) (η : Env n) (ρ : α → Matrix n)
    (a b : Fin n) : (e.evalBinding η ρ).Holds a b ↔
      e.prepare.1.1.denote η a ∧ e.prepare.1.2.denote η b ∧
        e.prepare.2.denote η (fun x => (ρ x).Holds) a b := by
  simp only [Expr.evalBinding, Matrix.Holds, tabulate_apply, Bool.and_eq_true, and_assoc,
    set_eval_iff, ← expr_eval_iff]

theorem check_test_iff {n : Nat} (k : CheckKind) (r : Matrix n) :
    k.test r = true ↔ k.holds r.Holds := by
  cases k with
  | empty | irreflexive => simp [CheckKind.test, CheckKind.holds, Matrix.Holds]
  | acyclic => exact r.acyclic_iff

theorem simple_check_iff {n : Nat} {α : Type} (k : CheckKind) (e : SimpleExpr α) (η : Env n)
    (ρ : α → Matrix n) : k.test ((e.eval η ρ).guard η.active) = true ↔
      k.holds (η.guarded (e.denote η (fun x => (ρ x).Holds))) := by
  rw [check_test_iff, guarded_eval_eq]

theorem observe_iff {n : Nat} (η : Env n) (r : Matrix n) (a b : Fin n) :
    (a, b) ∈ η.observe r ↔
      (η.active a = true ∧ η.visible a = true) ∧
      (η.active b = true ∧ η.visible b = true) ∧ r.Holds a b := by
  simp [Env.observe, List.mem_flatMap, List.mem_map, Matrix.Holds, and_assoc]
  constructor
  · rintro ⟨_, ha, hva, _, hr, hb, hvb, rfl, rfl⟩
    exact ⟨ha, hva, hb, hvb, hr⟩
  · rintro ⟨ha, hva, hb, hvb, hr⟩
    exact ⟨a, ha, hva, b, hr, hb, hvb, rfl, rfl⟩

theorem guarded_path_iff {n : Nat} (η : Env n) (r : Fin n → Fin n → Prop) (a b : Fin n) :
    Relation.TransGen (η.guarded r) a b ↔
      ∃ (ha : η.active a = true) (hb : η.active b = true),
        Relation.TransGen
          (fun (x y : {i : Fin n // η.active i = true}) => r x.val y.val) ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · intro path
    induction path with
    | single h => exact ⟨h.1, h.2.1, .single h.2.2⟩
    | tail _ edge ih =>
      rcases ih with ⟨ha, _, hpath⟩
      exact ⟨ha, edge.2.1, hpath.tail edge.2.2⟩
  · rintro ⟨ha, hb, path⟩
    suffices lift : ∀ {x y : {i : Fin n // η.active i = true}},
        Relation.TransGen (fun x y => r x.val y.val) x y →
          Relation.TransGen (η.guarded r) x.val y.val from lift path
    intro x y h
    induction h with
    | @single y h => exact .single ⟨x.property, y.property, h⟩
    | @tail y z _ edge ih => exact ih.tail ⟨y.property, z.property, edge⟩

private theorem set_visible {n : Nat} (η : Env n) (visible : Fin n → Bool) (e : SetExpr) (a : Fin n) :
    e.eval { η with visible := visible } a = e.eval η a := by
  induction e with
  | base s => cases s <;> rfl
  | _ => simp [SetExpr.eval, *]

private theorem simple_visible {n : Nat} {α : Type} (η : Env n) (visible : Fin n → Bool)
    (ref : α → Matrix n) (e : SimpleExpr α) :
    e.eval { η with visible := visible } ref = e.eval η ref := by
  induction e with
  | prim r => cases r <;> rfl
  | _ => simp [SimpleExpr.eval, set_visible, *]

private theorem expr_visible {n : Nat} {α : Type} (η : Env n) (visible : Fin n → Bool)
    (ref : α → Matrix n) (e : Expr α) :
    e.eval { η with visible := visible } ref = e.eval η ref := by
  cases e <;> simp [Expr.eval, simple_visible]

private theorem binding_visible {n : Nat} {α : Type} (η : Env n) (visible : Fin n → Bool)
    (ref : α → Matrix n) (e : Expr α) :
    e.evalBinding { η with visible := visible } ref = e.evalBinding η ref := by
  simp [Expr.evalBinding, set_visible, expr_visible]

theorem evalChecks_visible {n : Nat} (p : Program) (η : Env n) (visible : Fin n → Bool) :
    p.evalChecks { η with visible := visible } = p.evalChecks η := by
  have hcheck : ({ η with visible := visible } : Env n).evalCheck = η.evalCheck := by
    funext k e
    simp [Env.evalCheck, simple_visible]
  simp only [Program.evalChecks, binding_visible, hcheck]

private theorem map_labelled_checks {n : Nat} (η : Env n) (bindings : Bindings n)
    (cs : List Constraint) :
    (cs.mapM (fun (c : Constraint) => do return (c.label, ← c.checkWith bindings η.evalCheck))).map
        (List.map Prod.snd) = cs.mapM (fun c => c.checkWith bindings η.evalCheck) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    cases hc : c.checkWith bindings η.evalCheck with
    | error _ => rfl
    | ok b =>
      change (do
        let rest ← cs.mapM (fun (c : Constraint) => do return (c.label, ← c.checkWith bindings η.evalCheck))
        pure ((c.label, b) :: rest)).map (List.map Prod.snd) =
        (do let rest ← cs.mapM (fun (c : Constraint) => c.checkWith bindings η.evalCheck); pure (b :: rest))
      rw [← ih]
      cases cs.mapM (fun (c : Constraint) => do return (c.label, ← c.checkWith bindings η.evalCheck)) <;> rfl

theorem run_checks {n : Nat} (p : Program) (η : Env n) (r : Report n)
    (h : p.run η = .ok r) : p.evalChecks η = .ok (r.checks.map Prod.snd) := by
  unfold Program.run at h
  cases hb : p.evalBindings η with
  | error e => rw [hb] at h; contradiction
  | ok bindings =>
    simp only [hb, bind, Except.bind, Program.reportWith] at h
    cases hh : bindings.require .hb <;> simp only [hh] at h
    case error => contradiction
    case ok hbMat =>
      split at h
      · contradiction
      · rename_i checks hchecks
        split at h
        · contradiction
        · split at h
          · contradiction
          · cases h
            change (p.evalBindings η >>= fun bs => p.constraints.mapM
              (fun c => c.checkWith bs η.evalCheck)) = _
            rw [hb]
            change p.constraints.mapM (fun c => c.checkWith bindings η.evalCheck) = _
            rw [← map_labelled_checks]
            exact congrArg (Except.map (List.map Prod.snd)) hchecks

end Silmaril.Cerberus.Bmc.Cat.Proofs

module

public import Silmaril.Cerberus.Bmc.Cat.Program.Defs
public import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
import Silmaril.Proofs.Cerberus.Bmc.Cat.Correctness

public section

namespace Silmaril.Cerberus.Bmc.Cat

theorem SetExpr.eval_iff {n : Nat} (s : SetExpr) (η : Env n) (a : Fin n) :
    s.eval η a = true ↔ s.denote η a := Proofs.set_eval_iff s η a

theorem SimpleExpr.eval_iff {n : Nat} {α : Type} (e : SimpleExpr α) (η : Env n)
    (ρ : α → Matrix n) (a b : Fin n) :
    (e.eval η ρ).Holds a b ↔ e.denote η (fun x => (ρ x).Holds) a b :=
  Proofs.simple_eval_iff e η ρ a b

theorem SimpleExpr.guarded_eval_iff {n : Nat} {α : Type} (e : SimpleExpr α) (η : Env n)
    (ρ : α → Matrix n) (a b : Fin n) :
    ((e.eval η ρ).guard η.active).Holds a b ↔
      η.guarded (e.denote η (fun x => (ρ x).Holds)) a b :=
  Proofs.guarded_eval_iff e η ρ a b

theorem Expr.eval_iff {n : Nat} {α : Type} (e : Expr α) (η : Env n) (ρ : α → Matrix n)
    (a b : Fin n) : (e.eval η ρ).Holds a b ↔ e.denote η (fun x => (ρ x).Holds) a b :=
  Proofs.expr_eval_iff e η ρ a b

theorem Expr.evalBinding_iff {n : Nat} {α : Type} (e : Expr α) (η : Env n) (ρ : α → Matrix n)
    (a b : Fin n) : (e.evalBinding η ρ).Holds a b ↔
      e.prepare.1.1.denote η a ∧ e.prepare.1.2.denote η b ∧
        e.prepare.2.denote η (fun x => (ρ x).Holds) a b :=
  Proofs.binding_eval_iff e η ρ a b

theorem CheckKind.test_iff {n : Nat} (k : CheckKind) (r : Matrix n) :
    k.test r = true ↔ k.holds r.Holds := Proofs.check_test_iff k r

theorem SimpleExpr.check_iff {n : Nat} {α : Type} (k : CheckKind) (e : SimpleExpr α) (η : Env n)
    (ρ : α → Matrix n) : k.test ((e.eval η ρ).guard η.active) = true ↔
      k.holds (η.guarded (e.denote η (fun x => (ρ x).Holds))) :=
  Proofs.simple_check_iff k e η ρ

theorem Env.observe_iff {n : Nat} (η : Env n) (r : Matrix n) (a b : Fin n) :
    (a, b) ∈ η.observe r ↔
      (η.active a = true ∧ η.visible a = true) ∧
      (η.active b = true ∧ η.visible b = true) ∧ r.Holds a b :=
  Proofs.observe_iff η r a b

/-- The visibility mask affects diagnostic observations, not ordinary checks. -/
theorem Program.evalChecks_visible {n : Nat} (p : Program) (η : Env n) (visible : Fin n → Bool) :
    p.evalChecks { η with visible := visible } = p.evalChecks η :=
  Proofs.evalChecks_visible p η visible

/-- A successful report's labelled checks project to the ordinary checks;
UB and output diagnostics do not enter those results. -/
theorem Program.run_checks {n : Nat} (p : Program) (η : Env n) (r : Report n)
    (h : p.run η = .ok r) : p.evalChecks η = .ok (r.checks.map Prod.snd) :=
  Proofs.run_checks p η r h

/-- Every vertex of a nonempty guarded path, not just its endpoints, is active. -/
theorem Env.guarded_path_iff {n : Nat} (η : Env n) (r : Fin n → Fin n → Prop) (a b : Fin n) :
    Relation.TransGen (η.guarded r) a b ↔
      ∃ (ha : η.active a = true) (hb : η.active b = true),
        Relation.TransGen
          (fun (x y : {i : Fin n // η.active i = true}) => r x.val y.val) ⟨a, ha⟩ ⟨b, hb⟩ :=
  Proofs.guarded_path_iff η r a b

end Silmaril.Cerberus.Bmc.Cat

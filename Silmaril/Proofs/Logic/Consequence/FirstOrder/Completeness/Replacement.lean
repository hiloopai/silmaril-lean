module

public import Silmaril.Logic.Consequence.FirstOrder.Derivation.Thms

/-! Simultaneous capture-avoiding replacement of variables and nullary operations. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

open Silmaril.Logic.Institution.Examples.UFOL
open Silmaril.Consequence.FirstOrder

variable {S : Signature} {k l m : ℕ}

def constant (c : S.Op 0) : Term S k := .app c Fin.elim0

structure Sub (S : Signature) (k l : ℕ) where
  vars : Fin k → Term S l
  consts : S.Op 0 → Term S l

namespace Sub

def ofVars (σ : Fin k → Term S l) : Sub S k l := ⟨σ, constant⟩
def lift (σ : Sub S k l) : Sub S (k + 1) (l + 1) :=
  ⟨liftSubst σ.vars, fun c => (σ.consts c).shift⟩

def term (σ : Sub S k l) : Term S k → Term S l
  | .var i => σ.vars i
  | .app (n := 0) c _ => σ.consts c
  | .app (n := _ + 1) o xs => .app o fun i => σ.term (xs i)

def form : {k l : ℕ} → Sub S k l → Formula S k → Formula S l
  | _, _, σ, .eq a b => .eq (σ.term a) (σ.term b)
  | _, _, σ, .rel r xs => .rel r fun i => σ.term (xs i)
  | _, _, _, .tt => .tt
  | _, _, σ, .not p => .not (σ.form p)
  | _, _, σ, .and p q => .and (σ.form p) (σ.form q)
  | _, _, σ, .all p => .all (σ.lift.form p)

theorem constant_shift (c : S.Op 0) : (constant (k := k) c).shift = constant c :=
  congrArg (Term.app c) (Subsingleton.elim _ _)

theorem ofVars_lift (σ : Fin k → Term S l) : (ofVars σ).lift = ofVars (liftSubst σ) :=
  congrArg (Sub.mk _) (funext constant_shift)

theorem ofVars_term (σ : Fin k → Term S l) (t : Term S k) : (ofVars σ).term t = t.subst σ := by
  induction t with
  | var => rfl
  | @app n o xs ih =>
    cases n with
    | zero => exact congrArg (Term.app o) (Subsingleton.elim _ _)
    | succ => exact congrArg (Term.app o) (funext ih)

theorem ofVars_form (σ : Fin k → Term S l) (p : Formula S k) : (ofVars σ).form p = p.subst σ := by
  induction p generalizing l <;> simp [form, Formula.subst, ofVars_term, ofVars_lift, *]

theorem rename_term (ρ : Fin k → Fin l) (t : Term S k) : t.subst (Term.var ∘ ρ) = t.rename ρ := by
  induction t with
  | var => rfl
  | app o _ ih => exact congrArg (Term.app o) (funext ih)

theorem rename_form (ρ : Fin k → Fin l) (p : Formula S k) : p.subst (Term.var ∘ ρ) = p.rename ρ := by
  have liftRen {k l} (ρ : Fin k → Fin l) :
      liftSubst (Sg := S) (Term.var ∘ ρ) = Term.var ∘ liftRename ρ :=
    funext (Fin.cases rfl (fun _ => rfl))
  induction p generalizing l <;> simp [Formula.rename, Formula.subst, rename_term, *]

theorem id_term (t : Term S k) : t.subst Term.var = t := by
  induction t with
  | var => rfl
  | app o _ ih => exact congrArg (Term.app o) (funext ih)

theorem id_form (p : Formula S k) : p.subst Term.var = p := by
  have liftId {k} : liftSubst (Sg := S) (k := k) Term.var = Term.var :=
    funext (Fin.cases rfl (fun _ => rfl))
  induction p <;> simp [Formula.subst, id_term, *]

theorem term_shift (σ : Sub S k l) (t : Term S k) : σ.lift.term t.shift = (σ.term t).shift := by
  induction t with
  | var => rfl
  | @app n o xs ih =>
    cases n with
    | zero => rfl
    | succ => exact congrArg (Term.app o) (funext ih)

def comp (τ : Sub S l m) (σ : Sub S k l) : Sub S k m :=
  ⟨τ.term ∘ σ.vars, τ.term ∘ σ.consts⟩

theorem lift_comp (τ : Sub S l m) (σ : Sub S k l) : τ.lift.comp σ.lift = (τ.comp σ).lift :=
  congrArg₂ Sub.mk (funext (Fin.cases rfl (fun _ => term_shift τ _))) (funext fun _ => term_shift τ _)

theorem comp_term (τ : Sub S l m) (σ : Sub S k l) (t : Term S k) :
    τ.term (σ.term t) = (τ.comp σ).term t := by
  induction t with
  | var => rfl
  | @app n o xs ih =>
    cases n with
    | zero => rfl
    | succ => exact congrArg (Term.app o) (funext ih)

theorem comp_form (τ : Sub S l m) (σ : Sub S k l) (p : Formula S k) :
    τ.form (σ.form p) = (τ.comp σ).form p := by
  induction p generalizing l m <;> simp [form, comp_term, lift_comp, *]

def up : Sub S k (k + 1) := ofVars (Term.var ∘ Fin.succ)
def down (t : Term S k) : Sub S (k + 1) k := ofVars (Fin.cases t Term.var)

theorem up_term (t : Term S k) : up.term t = t.shift := (ofVars_term _ _).trans (rename_term _ _)
theorem up_form (p : Formula S k) : up.form p = p.shift := (ofVars_form _ _).trans (rename_form _ _)

theorem down_up (t : Term S k) : (down t).comp up = ofVars Term.var := rfl

theorem inst_shift (t a : Term S k) : t.shift.subst (Fin.cases a Term.var) = t := by
  rw [← ofVars_term, ← up_term, comp_term, ← down, down_up, ofVars_term, id_term]

theorem form_shift (σ : Sub S k l) (p : Formula S k) : σ.lift.form p.shift = (σ.form p).shift := by
  have eq : σ.lift.comp up = up.comp σ :=
    congrArg₂ Sub.mk (funext fun _ => (up_term _).symm) (funext fun _ => (up_term _).symm)
  rw [← up_form, ← up_form, comp_form, comp_form, eq]

theorem down_lift (a : Term S l) (σ : Sub S k l) :
    (down a).comp σ.lift = ⟨Fin.cases a σ.vars, σ.consts⟩ := by
  have h (t : Term S l) : (down a).term t.shift = t := (ofVars_term _ _).trans (inst_shift t a)
  exact congrArg₂ Sub.mk (funext (Fin.cases rfl (fun _ => h _))) (funext fun _ => h _)

theorem form_inst (σ : Sub S k l) (p : Formula S (k + 1)) (a : Term S k) :
    σ.form (p.inst a) = (σ.lift.form p).inst (σ.term a) := by
  have eq : σ.comp (down a) = (down (σ.term a)).comp σ.lift := by
    rw [down_lift]
    exact congrArg₂ Sub.mk (funext (Fin.cases rfl (fun _ => rfl))) rfl
  unfold Formula.inst
  rw [← ofVars_form, ← ofVars_form, ← down, ← down, comp_form, comp_form, eq]

theorem subst_inst (σ : Fin k → Term S l) (p : Formula S (k + 1)) (a : Term S l) :
    (p.subst (liftSubst σ)).inst a = p.subst (Fin.cases a σ) := by
  unfold Formula.inst
  rw [← ofVars_form, ← ofVars_form, ← down, ← ofVars_lift, comp_form, down_lift]
  exact ofVars_form _ _

end Sub

end Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

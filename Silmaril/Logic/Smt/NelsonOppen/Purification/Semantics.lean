module

public import Silmaril.Logic.Smt.NelsonOppen.Purification.Defs
public import Silmaril.Logic.Smt.NelsonOppen.Purification.Program

@[expose] public section

namespace Silmaril.Logic.Smt.NelsonOppen.Purification

open Silmaril.Logic.Institution.Examples

set_option allowUnsafeReducibility true in
attribute [local reducible] Language.toFOL Language.sum Language.inl Language.inr
  FOL.Structure.reduct EQ.Algebra.reduct Fin.cons

variable {S : Type} {L R : Language S} {k m n : Nat}
variable {Γ : Fin k → S} {Δ : Fin m → S} {Ξ : Fin n → S}

namespace ScopeExtension

@[simp] theorem refl_trans (e : NelsonOppen.ScopeExtension Γ Δ) :
    trans .refl e = e := by
  induction e with
  | refl => rfl
  | push e s ih => rw [trans, ih]

theorem trans_assoc {q : Nat} {Ω : Fin q → S} (e : NelsonOppen.ScopeExtension Γ Δ)
    (d : NelsonOppen.ScopeExtension Δ Ξ) (f : NelsonOppen.ScopeExtension Ξ Ω) :
    trans (trans e d) f = trans e (trans d f) := by
  induction f with
  | refl => rfl
  | push f s ih => simp only [trans, ih]

theorem restrict_trans {D : S → Type} (e : NelsonOppen.ScopeExtension Γ Δ)
    (d : NelsonOppen.ScopeExtension Δ Ξ) (ρ : ∀ i, D (Ξ i)) :
    (trans e d).restrict ρ = e.restrict (d.restrict ρ) := by
  induction d with
  | refl => rfl
  | push d s ih => exact ih (fun i => ρ i.succ)

end ScopeExtension

def Var.eval {D : S → Type} {s : S} (v : Var Γ s) (ρ : ∀ i, D (Γ i)) : D s :=
  v.property ▸ ρ v.val

@[simp] theorem Var.eval_term {s : S} (v : Var Γ s)
    (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)) :
    (v.term (L := L)).eval M.toAlgebra ρ = v.eval ρ := by
  obtain ⟨i, h⟩ := v
  cases h
  rfl

@[simp] theorem Var.eval_rename {D : S → Type} {s : S} (v : Var Γ s)
    (e : ScopeExtension Γ Δ) (ρ : ∀ i, D (Δ i)) :
    (v.rename e).eval ρ = v.eval (e.restrict ρ) := by
  induction e with
  | refl => rfl
  | push e s ih => exact ih (fun i => ρ i.succ)

def signHolds (positive : Bool) (p : Prop) : Prop :=
  if positive then p else ¬ p

@[simp] theorem holds_signed (positive : Bool) (φ : FOL.Formula L.toFOL Γ)
    (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Γ i)) :
    (signed positive φ).Holds M ρ ↔ signHolds positive (φ.Holds M ρ) := by
  cases positive <;> rfl

def Assertion.Holds (a : Assertion L Γ) (M : FOL.Structure L.toFOL)
    (ρ : ∀ i, M.carrier (Γ i)) : Prop :=
  match a with
  | .eq pos lhs rhs => signHolds pos (lhs.eval ρ = rhs.eval ρ)
  | .rel pos r args => signHolds pos (M.rel r fun j => (args j).eval ρ)

theorem Assertion.holds_toFormula (a : Assertion L Γ) (e : ScopeExtension Γ Δ)
    (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Δ i)) :
    (a.toFormula e).Holds M ρ ↔ a.Holds M (e.restrict ρ) := by
  cases a with
  | eq pos lhs rhs =>
    simp only [Assertion.toFormula, Assertion.Holds, holds_signed, FOL.Formula.Holds, Var.eval_term]
    exact Iff.of_eq (congrArg (signHolds pos) (congrArg₂ Eq
      (Var.eval_rename lhs e ρ) (Var.eval_rename rhs e ρ)))
  | rel pos r args =>
    simp only [Assertion.toFormula, Assertion.Holds, holds_signed, FOL.Formula.Holds, Var.eval_term]
    have h := funext fun j => Var.eval_rename (args j) e (D := M.carrier) ρ
    exact Iff.of_eq (congrArg (fun xs => signHolds pos (M.rel r xs)) h)

namespace Program

variable {α β : Family S}

abbrev Assignment (M : FOL.Structure (L.sum R).toFOL) (Γ : Fin k → S) :=
  ∀ i, M.carrier (Γ i)

abbrev Post (M : FOL.Structure (L.sum R).toFOL) (Γ : Fin k → S) (α : Family S) :=
  ∀ {m} {Δ : Fin m → S}, ScopeExtension Γ Δ → Assignment M Δ → α m Δ → Prop

/-- Evaluate each definition at its introduction and require every assertion along the way. -/
def Runs (M : FOL.Structure (L.sum R).toFOL) :
    {k : Nat} → {Γ : Fin k → S} → Program L R α Γ → Assignment M Γ → Post M Γ α → Prop
  | _, _, .done a, ρ, post => post .refl ρ a
  | _, _, .define (s := s) op args next, ρ, post =>
    let x := M.op op (fun j => (args j).eval ρ)
    Runs M next (Fin.cons x ρ) fun e τ a => post (ScopeExtension.trans (.push .refl s) e) τ a
  | _, _, .assertLeft a next, ρ, post =>
    a.Holds ((FOL.Structure.reduct (L.inl R)).obj M) ρ ∧ Runs M next ρ post
  | _, _, .assertRight a next, ρ, post =>
    a.Holds ((FOL.Structure.reduct (L.inr R)).obj M) ρ ∧ Runs M next ρ post

theorem runs_bind (p : Program L R α Γ)
    (f : ∀ {m} {Δ : Fin m → S}, ScopeExtension Γ Δ → α m Δ → Program L R β Δ)
    (M : FOL.Structure (L.sum R).toFOL) (ρ : Assignment M Γ) (post : Post M Γ β) :
    Runs M (p.bind f) ρ post ↔ Runs M p ρ (fun e τ a =>
      Runs M (f e a) τ (fun d υ b => post (ScopeExtension.trans e d) υ b)) := by
  induction p with
  | done a => simp only [bind, Runs, ScopeExtension.refl_trans]
  | define op args next ih => simp only [bind, Runs, ih, ScopeExtension.trans_assoc]
  | assertLeft a next ih => simp only [bind, Runs, ih]
  | assertRight a next ih => simp only [bind, Runs, ih]

private theorem holdsList_cons {Sig : FOL.Signature} {ctx : Fin k → Sig.S}
    (M : FOL.Structure Sig) (f : FOL.Formula Sig ctx) (fs : List (FOL.Formula Sig ctx))
    (ρ : ∀ i, M.carrier (ctx i)) :
    HoldsList M (f :: fs) ρ ↔ f.Holds M ρ ∧ HoldsList M fs ρ := by
  simp only [HoldsList, List.mem_cons, forall_eq_or_imp]

private theorem holds_definition {w : Fin n → S} {s : S} (op : L.Op n w s)
    (args : ∀ j, Var Γ (w j)) (e : ScopeExtension (Fin.cons s Γ) Δ)
    (M : FOL.Structure L.toFOL) (ρ : ∀ i, M.carrier (Δ i)) :
    (definition op args e).Holds M ρ ↔
      e.restrict ρ 0 = M.op op (fun j => (args j).eval (fun i => e.restrict ρ i.succ)) := by
  simp only [definition, FOL.Formula.Holds, EQ.Term.eval, Var.eval_term]
  have hl := Var.eval_rename (⟨0, rfl⟩ : Var (Fin.cons s Γ) s) e (D := M.carrier) ρ
  have hr := funext fun j => (Var.eval_rename ((args j).rename (.push .refl s)) e
    (D := M.carrier) ρ).trans (Var.eval_rename (args j) (.push .refl s)
      (D := M.carrier) (e.restrict ρ))
  exact Iff.of_eq (congrArg₂ Eq hl (congrArg (fun xs => M.op op xs) hr))

private theorem cons_eq_iff {D : Fin (k + 1) → Type}
    (η : ∀ i, D i) (ρ : ∀ i : Fin k, D i.succ)
    (value : (∀ i : Fin k, D i.succ) → D 0) :
    η = Fin.cons (value ρ) ρ ↔
      (fun i : Fin k => η i.succ) = ρ ∧ η 0 = value (fun i => η i.succ) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨tail, head⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact head.trans (congrArg value tail)
    · exact congrFun tail i

/-- The formulas of a finished program admit exactly the executions of its definitions
and assertions, with the same original assignment and return value. -/
theorem runs_iff_exists (p : Program L R α Γ) (M : FOL.Structure (L.sum R).toFOL)
    (ρ : Assignment M Γ) (post : ∀ {m} {Δ : Fin m → S}, Assignment M Δ → α m Δ → Prop) :
    Runs M p ρ (fun _ τ a => post τ a) ↔
      ∃ τ, p.finish.output.extension.restrict τ = ρ ∧
        p.finish.output.Holds M τ ∧ post τ p.finish.value := by
  induction p with
  | done a =>
    constructor
    · intro hp
      refine ⟨ρ, rfl, ⟨?_, ?_⟩, hp⟩
      · intro _ hf
        exact nomatch hf
      · intro _ hf
        exact nomatch hf
    · rintro ⟨τ, hτ, _, hp⟩
      change τ = ρ at hτ
      subst τ
      exact hp
  | @define k ctx n w s op args next ih =>
    simp only [Runs, ih]
    let D : Fin (k + 1) → Type := fun i => M.carrier (Fin.cons (α := fun _ : Fin (k + 1) => S) s ctx i)
    have hcons (τ : Assignment M next.finish.output.scope) (op : (L.sum R).Op n w s) :=
      @cons_eq_iff k D (next.finish.output.extension.restrict τ) ρ
        (fun η => M.op op fun j => (args j).eval η)
    cases op <;>
      simp only [finish, ScopeExtension.restrict_trans, NelsonOppen.ScopeExtension.restrict,
        Purification.Holds, holdsList_cons, holds_definition (L := L), holds_definition (L := R)] <;>
      apply exists_congr <;>
      intro τ
    case inl op =>
      constructor
      · rintro ⟨h, ⟨hl, hr⟩, hp⟩
        obtain ⟨ht, hh⟩ := (hcons τ (.inl op)).1 h
        exact ⟨ht, ⟨⟨hh, hl⟩, hr⟩, hp⟩
      · rintro ⟨ht, ⟨⟨hh, hl⟩, hr⟩, hp⟩
        exact ⟨(hcons τ (.inl op)).2 ⟨ht, hh⟩, ⟨hl, hr⟩, hp⟩
    case inr op =>
      constructor
      · rintro ⟨h, ⟨hl, hr⟩, hp⟩
        obtain ⟨ht, hh⟩ := (hcons τ (.inr op)).1 h
        exact ⟨ht, ⟨hl, ⟨hh, hr⟩⟩, hp⟩
      · rintro ⟨ht, ⟨hl, ⟨hh, hr⟩⟩, hp⟩
        exact ⟨(hcons τ (.inr op)).2 ⟨ht, hh⟩, ⟨hl, hr⟩, hp⟩
  | assertLeft a next ih =>
    simp only [Runs, ih, finish, Purification.Holds, holdsList_cons,
      Assertion.holds_toFormula (L := L)]
    constructor
    · rintro ⟨ha, τ, rfl, ⟨hl, hr⟩, hp⟩
      exact ⟨τ, rfl, ⟨⟨ha, hl⟩, hr⟩, hp⟩
    · rintro ⟨τ, rfl, ⟨⟨ha, hl⟩, hr⟩, hp⟩
      exact ⟨ha, τ, rfl, ⟨hl, hr⟩, hp⟩
  | assertRight a next ih =>
    simp only [Runs, ih, finish, Purification.Holds, holdsList_cons,
      Assertion.holds_toFormula (L := R)]
    constructor
    · rintro ⟨ha, τ, rfl, ⟨hl, hr⟩, hp⟩
      exact ⟨τ, rfl, ⟨hl, ⟨ha, hr⟩⟩, hp⟩
    · rintro ⟨τ, rfl, ⟨hl, ⟨ha, hr⟩⟩, hp⟩
      exact ⟨ha, τ, rfl, ⟨hl, hr⟩, hp⟩

end Program

end Silmaril.Logic.Smt.NelsonOppen.Purification

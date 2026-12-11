module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Defs

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Proofs
open Core Elaboration Literals Equations Enumeration Comprehension
variable {w : World} (on : w.rules.isSome) {n d} {Γ : Ctx n d} {a : Ty n}

include on in
theorem strict_eval (δ : TyEnv n) (ρ : @Env n d w.types δ Γ) (D : Term w.frag Γ (ord a)) (gt : Bool) :
    letI := w.types
    (strict D gt).eval w.runtime δ ρ =
      if gt then (D.eval w.runtime δ ρ).2.2.2.1 else (D.eval w.runtime δ ρ).2.1 := by
  let _ := w.types
  cases gt <;> simp only [strict, Bool.false_eq_true, ↓reduceIte] <;>
    erw [Classes.Dictionary.project_eval w.runtime δ ρ _ (w.dataLaw on)] <;> rfl

theorem lex_iff {α β : Type} [PartialOrder α] [LT β] (lt le : α → α → Bool) (r : β → β → Bool)
    (a : ∀ x y, lt x y = true ↔ x < y) (b : ∀ x y, le x y = true ↔ x ≤ y)
    (c : ∀ x y, r x y = true ↔ x < y) (x y : α × β) :
    lex lt le r x y = true ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  by_cases l : x.1 < y.1
  · simp [lex, a, l]
  by_cases eq : x.1 = y.1
  · simp [lex, a, b, c, eq]
  have h : ¬ x.1 ≤ y.1 := fun h => l (lt_of_le_of_ne h eq)
  simp [lex, a, b, l, eq, h]

section
variable (δ : TyEnv 2) (A : @Val _ w.types δ (ord left)) (B : @Val _ w.types δ (ord right))
  (x y : @Val _ w.types δ both)
include on

theorem less_eq (l : Less w) :
    w.runtime _ l.sym δ A B x y = lex A.2.1 A.2.2.1 B.2.1 x y := by
  let _ := w.types
  erw [l.agrees]
  simp only [less, Standard.VerifiedTargets.Emitted.Comparison.cond, fst, snd, pair, Term.value, Term.eval, Term.eval_map, w.dataLaw on]
  let ρ : Env δ pairCtx := (((Recursion.emptyEnv δ).push (a := ord left) A).push (a := ord right) B).push (a := both.prod both) (x,y)
  let a : Term w.frag pairCtx (ord left) := .var 2
  let b : Term w.frag pairCtx (ord right) := .var 1
  change lex ((strict a false).eval w.runtime δ ρ) ((weak a).eval w.runtime δ ρ) ((strict b false).eval w.runtime δ ρ) x y = _
  erw [strict_eval on, strict_eval on, weak, Classes.Dictionary.project_eval w.runtime δ ρ _ (w.dataLaw on)]
  rfl

theorem greater_eq {l : Less w} (g : Greater l) :
    w.runtime _ g.sym δ A B x y = lex A.2.1 A.2.2.1 B.2.1 y x := by
  erw [g.agrees]
  exact less_eq on δ A B y x l

end

variable {L : LogicLib w} {k : Codec w} {Q : Full w} {F : Filter L k Q}
  (δ : TyEnv 1) (z : Bool) (D : @Val _ w.types δ (ord Var)) (p : (δ 0).carrier) (s : @Val _ w.types δ Pred)
include on

theorem split_eq (u : Checked F) :
    w.runtime _ u.sym δ z D p s =
      (w.runtime _ F.sym δ z (D.2.2.2.1 p) s, w.runtime _ F.sym δ z (D.2.1 p) s) := by
  let _ := w.types
  erw [u.agrees]
  simp only [split, side, pair, Term.value, Term.eval, Term.eval_map, w.dataLaw on]
  erw [strict_eval on, strict_eval on]
  rfl

theorem member_eq {m : Symbol w .member} (u : CheckedMember F m) :
    w.runtime _ u.sym δ z D p s =
      (w.runtime _ F.sym δ z (D.2.1 p) s, w.runtime _ m.sym δ z p s, w.runtime _ F.sym δ z (D.2.2.2.1 p) s) := by
  let _ := w.types
  erw [u.agrees]
  simp only [splitMember, side, pair, Term.value, Term.eval, Term.eval_map, w.dataLaw on, inst]
  erw [strict_eval on, strict_eval on,
    eq_of_heq ((Ref.mk _ m.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ _)]
  rfl

variable (h : Carriers w.types)

theorem split_spec (u : Checked F) :
    let v := w.runtime _ u.sym δ z D p s
    h.elts δ Var v.1 = {x ∈ h.elts δ Var s | D.2.2.2.1 p x = true} ∧
    h.elts δ Var v.2 = {x ∈ h.elts δ Var s | D.2.1 p x = true} := by
  erw [split_eq on]
  exact ⟨filter_spec h L k Q δ z _ s F, filter_spec h L k Q δ z _ s F⟩

theorem member_spec {A} (g : Carriers A) {m : Symbol w .member} (ok : Realized .member (Schemas.member g) w.frame)
    (u : CheckedMember F m) :
    let v := w.runtime _ u.sym δ z D p s
    h.elts δ Var v.1 = {x ∈ h.elts δ Var s | D.2.1 p x = true} ∧
    (v.2.1 = true ↔ p ∈ h.elts δ Var s) ∧
    h.elts δ Var v.2.2 = {x ∈ h.elts δ Var s | D.2.2.2.1 p x = true} := by
  have e : w.types = A := ok.choose
  subst A
  erw [member_eq on, m.runtime_eq ok]
  exact ⟨filter_spec h L k Q δ z _ s F, h.member_iff .hol none δ s p, filter_spec h L k Q δ z _ s F⟩

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Proofs

module

public import Silmaril.Logic.Isabelle.Logics.Cube.Defs
public import Silmaril.Proofs.Logic.Isabelle.Logics.Cube.Typing

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Cube

open Silmaril.Logic.Isabelle.Logics.Cube Silmaril.Calculi.LambdaCube

private def noBox : Term → Prop
  | .sort s => s ≠ .box
  | .var _ => True
  | .app a b | .lam a b | .pi a b => noBox a ∧ noBox b

private theorem noBox_rename (t : Term) (r : ℕ → ℕ) : noBox (t.rename r) ↔ noBox t := by
  induction t generalizing r <;> simp_all [Pseudo.rename, noBox]

private theorem typed_noBox {c : Corner} {Γ t A} (h : HasType c.specification Γ t A) :
    noBox t := by
  induction h with
  | start a => obtain ⟨rfl, _⟩ := a; exact CubeSort.noConfusion
  | var => trivial
  | weak _ _ ih _ => exact (noBox_rename _ _).2 ih
  | pi _ _ _ ih j | app _ _ ih j => exact ⟨ih, j⟩
  | lam _ _ ih j => exact ⟨j.1, ih⟩
  | conv _ _ _ ih _ => exact ih

theorem expansion_not_typed (c : Corner) (A : Term) :
    ¬ HasType c.specification [] expansion A :=
  fun h => (typed_noBox h).2 rfl

theorem expansion_source (c : Corner) :
    (system c .source).derives [] (.typing [] expansion (.sort .box)) := by
  have he : Pseudo.Conv (.sort .star) expansion := (Pseudo.Conv.beta (.sort CubeSort.box) (.sort .star) (.sort .box)).symm
  have h := derive (c := c) (p := .source) .start (by simp)
  refine derive (.rewriteTerm (t := .sort .star) rfl) ?_
  simpa using And.intro h (conversion (c := c) (p := .source) he)

private theorem star_type {c : Corner} {Γ t A} (h : HasType c.specification Γ t A) :
    Γ = [] → t = .sort .star → Pseudo.Conv (.sort .box) A := by
  induction h with
  | start a => obtain ⟨rfl, rfl⟩ := a; exact fun _ _ => .refl _
  | var | weak => intro e; cases e
  | pi | lam | app => intro _ e; cases e
  | conv _ he _ ih _ => exact fun g e => (ih g e).trans he

private theorem stlc_no_poly {Γ t A} (h : HasType Corner.stlc.specification Γ t A) :
    Γ = [] → t ≠ Corner.polymorphicIdentityType := by
  induction h with
  | start | lam | app => intro _ e; cases e
  | var | weak => intro e; cases e
  | conv _ _ _ ih _ => exact ih
  | pi ha _ hr _ _ =>
    intro g e
    have hs := (star_type ha g (Pseudo.pi.inj e).1).sort_inj
    rcases hr.2 with a | a | a | a
    · cases hs.trans a.1
    all_goals cases a.2.2

theorem stlc_no_identity_type :
    ¬ HasType Corner.stlc.specification [] Corner.polymorphicIdentityType (.sort .star) :=
  fun h => stlc_no_poly h rfl rfl

end Silmaril.Proofs.Logic.Isabelle.Logics.Cube

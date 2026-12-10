module

public import Silmaril.Logic.Lem.ToIsabelle.Institution

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Proofs

open Core
open HOLLight (Tm)
open Isabelle

variable {n d : Nat} {F : Fragment} {Γ : Ctx n d} {a : Ty n}
  (X : List (Ty n))

private theorem var_succ (i h : Nat) (A : Ty n) :
    (Lem.ToHOL.var X h i A).weaken = Lem.ToHOL.var X (h + 1) (i + 1) A := by
  by_cases e : i < h <;> simp [Lem.ToHOL.var, e, Tm.weaken, Tm.rename]

/-- Opening the ambient indices commutes with compilation, including
under object lambdas. Their own bound indices must remain bound. -/
private theorem subst_emit (t : Term F Γ a) (k h : Nat) (σ : Nat → Tm)
    (hs : ∀ i : Fin d, σ i.val = Lem.ToHOL.var X h i.val (Γ i)) :
    (term X k t).subst σ = Lem.ToHOL.emit X (fun j _ => j) h k t := by
  induction t generalizing k h σ with
  | var i => simpa [term, Lem.ToHOL.emit, Lem.ToHOL.var, Tm.subst] using hs i
  | global => rfl
  | bool b => cases b <;> rfl
  | lam t ih =>
    apply congrArg (Tm.lam _)
    apply ih
    exact Fin.cases rfl fun i => (congrArg Tm.weaken (hs i)).trans (var_succ X i.val h _)
  | app _ _ ih ik => exact congrArg₂ Tm.app (ih k h σ hs) (ik _ h σ hs)

private theorem noFree (t : Term F Γ a) (k : Nat) : (term X k t).freeVars = [] := by
  induction t generalizing k with
  | var i => simp [term, Lem.ToHOL.emit, Lem.ToHOL.var, Tm.freeVars]
  | global => rfl
  | bool b => cases b <;> rfl
  | lam _ ih => exact ih _
  | app _ _ ih ik => exact congrArg₂ (· ++ ·) (ih _) (ik _)

@[expose] def names (Γ : Ctx n d) (i : Nat) : Tm :=
  .fvar i ((ctx X Γ)[i]?.getD .bool)

theorem open_names (t : Term F Γ a) :
    (fits t).checked.term.subst (names (frame t).types Γ) = Lem.ToHOL.term t := by
  apply subst_emit
  intro i
  simp [names, ctx, Lem.ToHOL.var, ty]

universe u

/-- The two closures agree in any Pure model, even one with a nonstandard
interpretation of Trueprop. Match arbitrary locals with their free names. -/
theorem valid_compare (t : Term F Γ .bool) (M : Pure.Model.{u} (frame t).sig) :
    Pure.Valid M (fits t).sentence ↔
      Pure.Valid M (Isabelle.HOL.translate (Lem.ToHOL.sequent t.close)) := by
  let Δ := ctx (frame t).types Γ
  have tr : (Isabelle.HOL.translate (S := (frame t).sig) (Lem.ToHOL.sequent t.close)).val =
      .trueprop (Lem.ToHOL.term t) := by
    have hn : (∅ : Finset Tm).toList = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp)
    simp [hn, Isabelle.HOL.translate, Isabelle.HOL.chain, Lem.ToHOL.sequent,
      Lem.ToHOL.Represents.sequent, Institution.Metatheory.HOL.Seq.closed, Term.close]
  have atPoint (ρ : HOLLight.TypeValuation.{u}) (ν μ : HOLLight.FreeEnv M.object ρ)
      (π : Nat → Prop) (η : HOLLight.BoundEnv M.object ρ Δ)
      (agree : ∀ i A hi, μ i A = η i A hi) :
      Pure.Holds M ρ ν π η (.trueprop (fits t).checked.term) ↔
        Pure.Holds M ρ μ π HOLLight.BoundEnv.empty (.trueprop (Lem.ToHOL.term t)) := by
    have ev := (fits t).checked.eval_denote M.object ρ ν η
    have hf := ev.congr_free μ (by
      intro i A hi
      change (i, A) ∈ (term (frame t).types 0 t).freeVars at hi
      rw [noFree] at hi
      cases hi)
    have eo := hf.subst (names (frame t).types Γ) HOLLight.BoundEnv.empty (by
      intro i A hi hw
      unfold names
      rw [hi, Option.getD_some, ← agree i A hi]
      exact .fvar _ i hw)
    rw [open_names] at eo
    exact ⟨fun ⟨_, h, hj⟩ => ⟨_, eo, h.unique ev ▸ hj⟩,
      fun ⟨_, h, hj⟩ => ⟨_, ev, h.unique eo ▸ hj⟩⟩
  unfold Pure.Valid
  rw [tr]
  constructor
  · intro h ρ ν π
    let η : HOLLight.BoundEnv M.object ρ Δ := fun i A _ => ν i A
    exact (atPoint ρ ν ν π η (fun _ _ _ => rfl)).mp
      ((Isabelle.HOL.Shallow.holds_close _ _ _ _ _).mp (h ρ ν π) η)
  · intro h ρ ν π
    apply (Isabelle.HOL.Shallow.holds_close _ _ _ _ _).mpr
    intro η
    let μ : HOLLight.FreeEnv M.object ρ :=
      fun i A => if hi : Δ[i]? = some A then η i A hi else ν i A
    exact (atPoint ρ ν μ π η (fun _ _ hi => dite_eq_left hi)).mpr (h ρ μ π)

end Silmaril.Logic.Lem.ToIsabelle.Proofs

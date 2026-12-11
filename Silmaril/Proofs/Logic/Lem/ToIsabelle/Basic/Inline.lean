module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Inline.Defs

namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Inline.Proofs

open Core Indreln.Binders
open Library.Basic (Op)
open Directives.Linker (sameRef)

variable {F : Fragment} {n d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k} {a : Ty n}

private theorem refs_var (i : Fin d) (h : Γ i = a) :
    Lem.ToHOL.refs (h ▸ (.var i : Term F Γ (Γ i))) = [] := by cases h; rfl

private theorem refs_rename (f : Ren Γ Δ) (t : Term F Γ a) :
    Lem.ToHOL.refs (rename f t) = Lem.ToHOL.refs t := by
  induction t generalizing k with
  | var i => exact refs_var _ _
  | bool | global => rfl
  | app _ _ hf hx => exact congrArg₂ (· ++ ·) (hf f) (hx f)
  | lam _ ih => exact ih (f.push _)

variable (eq : F.SymbolEq) (r : Ref F n) (i : Fin d) (h : Γ i = r.type)

private theorem refs_redirect (t : Term F Γ a) :
    Lem.ToHOL.refs (redirect eq r i h t) =
      (Lem.ToHOL.refs t).filter (fun s => (sameRef eq r s).isNone) := by
  induction t with
  | var | bool => rfl
  | global s =>
    unfold redirect
    cases e : sameRef eq r s <;> simp [Lem.ToHOL.refs, e, refs_var]
  | lam _ ih => exact ih _ _
  | app _ _ hf hx => simp only [redirect, Lem.ToHOL.refs, hf, hx, List.filter_append]

public theorem residual (c : F.Const Op.structural.scheme) (A : Ty n) (t : Term F Γ a) :
    (binding eq c A t).refs =
      (Lem.ToHOL.refs t).filter (fun s => (sameRef eq (ref c A) s).isNone) := by
  change Lem.ToHOL.refs (body eq c A t) = _
  erw [body, refs_redirect, refs_rename]

variable {T : TypeModel} (M : Model F) (δ : TyEnv n)

private theorem eval_var (xs : Env δ Γ) (hi : Γ i = a) :
    (hi ▸ (.var i : Term F Γ (Γ i))).eval M δ xs = hi ▸ xs i := by cases hi; rfl

private theorem eval_redirect (t : Term F Γ a) (xs : Env δ Γ) (value : h ▸ xs i = r.eval M δ) :
    (redirect eq r i h t).eval M δ xs = t.eval M δ xs := by
  induction t with
  | var | bool => rfl
  | global s =>
    unfold redirect
    cases sameRef eq r s with
    | none => rfl
    | some e =>
      cases e.down
      exact (eval_var i M δ xs h).trans value
  | app _ _ hf hx => simp only [redirect, Term.eval, hf i h xs value, hx i h xs value]
  | lam _ ih => exact funext fun x => ih i.succ h (xs.push x) value

private theorem evaluated (c : F.Const Op.structural.scheme) (A : Ty n) (t : Term F Γ a) (xs : Env δ Γ) :
    (template eq c A t).eval M δ xs ((ref c A).eval M δ) = t.eval M δ xs :=
  (eval_redirect eq (ref c A) 0 rfl M δ _ (xs.push _) rfl).trans (eval_rename _ _ _ _ _)

universe u
open HOLLight (Eval)
private theorem opened {sig : HOLLight.Signature} {N : HOLLight.Model.{u} sig} {ρ ν B C f x b z}
    (hf : Eval N ρ ν .empty (.lam B b) (.arr B C) f) (hx : Eval N ρ ν .empty z B x) :
    Eval N ρ ν .empty (b.open z) C (f x) := by
  cases hf with
  | lam _ h => exact (h x).open hx

variable {v : Elaboration.Frame} {c : v.frag.Const Op.structural.scheme}
  (law : Op.structural.Realized v) (found : v.lookup Op.structural.key = some ⟨_, c⟩)
  (cmp : v.frag.SymbolEq) (A : Ty n) (t : Term v.frag Γ a)

include law found in
public theorem denote {δ : TyEnv n} {N : HOLLight.Model.{u} (layout cmp c A t).sig}
    (R : Lem.ToHOL.Representation (binding cmp c A t) v.runtime δ N)
    (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv N ρ) :
    letI := v.types
    (checked cmp c A t).denote N ρ ν .empty =
      R.encode ρ (covers cmp c A t) (t.eval v.runtime δ (R.pull ρ (Lem.ToHOL.fits (template cmp c A t)) ν .empty)) := by
  let _ := v.types
  let s := template cmp c A t
  let syntaxOk := Lem.ToHOL.represents_term s
  let fit := Lem.ToHOL.fits s
  have cover := syntaxOk.covers fit.covers
  have hf := (R.eval_iff (Δ := []) ρ syntaxOk fit ν .empty _).mpr rfl
  have hc := encoded_eq (σ := fun _ => A) law found R ρ (Lem.ToHOL.covers_arr.mp cover).1
  have hx := Eval.const (ν := ν) .empty (.eq (Lem.ToHOL.wellFormed (Lem.ToHOL.covers_arr.mp
    (Lem.ToHOL.covers_arr.mp cover).1).1))
  have result := opened hf (hc.symm ▸ hx)
  have h := ((checked cmp c A t).eval_denote N ρ ν .empty).unique result
  exact h.trans ((R.app ρ cover _ _).trans (congrArg _ (evaluated cmp _ δ c A t _)))

variable (p : Term v.frag Γ .bool)

include law found in
public theorem valid_iff {δ : TyEnv n} (N : Isabelle.Pure.Model.{u} (layout cmp c A p).sign)
    (hj : N.judge = HOLLight.Carrier.Truth)
    (R : Lem.ToHOL.Representation (binding cmp c A p) v.runtime δ N.object) :
    letI := v.types
    Isabelle.Pure.Valid N (sentence cmp c A p) ↔ ∀ xs, p.eval v.runtime δ xs = true := by
  let _ := v.types
  rcases N with ⟨N, j⟩
  cases hj
  let h := Lem.ToHOL.fits (template cmp c A p)
  have point (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv N ρ) :
      HOLLight.Holds N ρ ν (checked cmp c A p).term ↔ p.eval v.runtime δ (R.pull ρ h ν .empty) = true :=
    ((checked cmp c A p).holds_iff N ρ ν).trans (iff_of_eq (congrArg HOLLight.Carrier.Truth
      ((denote law found cmp A p R ρ ν).trans (R.bool ρ _))))
  constructor
  · intro valid xs
    let ρ : HOLLight.TypeValuation.{u} := fun _ => .unit
    obtain ⟨ν, rfl⟩ := R.pull_onto ρ h xs
    exact (point ρ ν).mp (valid ρ ν (fun _ => False))
  · exact fun yes ρ ν _ => (point ρ ν).mpr (yes _)

end Silmaril.Logic.Lem.ToIsabelle.Basic.Inline.Proofs

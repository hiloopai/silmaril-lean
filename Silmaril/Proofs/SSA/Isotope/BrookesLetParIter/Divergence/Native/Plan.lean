module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Thms
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Congruence

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless.TypedEquiv
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a b : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}
  {da : HasType Instr Γ β a A} {db : HasType Instr Γ β b A}

set_option backward.isDefEq.respectTransparency false in
theorem compares_of (rules : Discharge ν) (d : Deriv (⊥ : Bool) Γ da db) : Compares d := by
  induction d with
  | refl => exact fun _ _ => mutual_refl _
  | symm _ ih => exact fun γ ρ => mutual_symm (ih γ ρ)
  | trans _ _ ih jh => exact fun γ ρ => mutual_trans (ih γ ρ) (jh γ ρ)
  | sub _ _ ih => exact fun γ ρ => mutual_bind (ih γ ρ) (fun _ => mutual_refl _)
  | op _ ih => exact fun γ ρ => mutual_bind (ih γ ρ) (fun _ => mutual_refl _)
  | let₁ _ _ ih jh => exact fun γ ρ => mutual_bind (ih γ ρ) (fun a => jh γ (ρ, a))
  | pair _ _ ih jh =>
    exact fun γ ρ => mutual_bind (ih γ ρ) (fun _ =>
      mutual_bind (jh γ ρ) (fun _ => mutual_refl _))
  | let₂ _ _ ih jh =>
    exact fun γ ρ => mutual_bind (ih γ ρ) (fun ab => jh γ ((ρ, ab.1), ab.2))
  | inl _ ih => exact fun γ ρ => mutual_bind (ih γ ρ) (fun _ => mutual_refl _)
  | inr _ ih => exact fun γ ρ => mutual_bind (ih γ ρ) (fun _ => mutual_refl _)
  | case _ _ _ ih jh kh =>
    exact fun γ ρ => mutual_bind (ih γ ρ) (fun
      | .inl a => jh γ (ρ, a)
      | .inr b => kh γ (ρ, b))
  | abort _ ih => exact fun γ ρ => mutual_bind (ih γ ρ) (fun e => nomatch e)
  | iter _ _ ih jh => exact fun γ ρ => mutual_iterate (ih γ ρ) (fun a => jh γ (ρ, a))
  | letBeta hp d e => exact fun γ ρ => equivalent_letBeta hp d e γ ρ
  | letEta d => exact fun γ ρ => equivalent_letEta d γ ρ
  | unitEta d => exact fun γ ρ => equivalent_unitEta d γ ρ
  | pairBeta d e f => exact fun γ ρ => equivalent_pairBeta d e f γ ρ
  | pairEta d => exact fun γ ρ => equivalent_pairEta d γ ρ
  | caseBetaL d e f => exact fun γ ρ => equivalent_caseBetaL d e f γ ρ
  | caseBetaR d e f => exact fun γ ρ => equivalent_caseBetaR d e f γ ρ
  | caseEta d => exact fun γ ρ => equivalent_caseEta d γ ρ
  | bindOp d e => exact rules (.bindOp d e) trivial trivial
  | bindLet d e f => exact fun γ ρ => equivalent_bindLet d e f γ ρ
  | bindLetPair d e f => exact fun γ ρ => equivalent_bindLetPair d e f γ ρ
  | bindLetCase d e f g => exact fun γ ρ => equivalent_bindLetCase d e f g γ ρ
  | bindPair d e => exact rules (.bindPair d e) trivial trivial
  | bindCase d e f => exact rules (.bindCase d e f) trivial trivial
  | emptyInitial d e f => exact fun γ ρ => equivalent_emptyInitial d e f γ ρ
  | iterFixpoint d e => exact rules (.iterFixpoint d e) trivial trivial
  | iterNaturality d e f => exact rules (.iterNaturality d e f) trivial trivial
  | iterCodiagonal d e => exact rules (.iterCodiagonal d e) trivial trivial
  | iterUniformity d h hp e f square ih =>
    exact rules (.iterUniformity d h hp e f square) trivial ih
  | iterBind d e => exact rules (.iterBind d e) trivial trivial

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

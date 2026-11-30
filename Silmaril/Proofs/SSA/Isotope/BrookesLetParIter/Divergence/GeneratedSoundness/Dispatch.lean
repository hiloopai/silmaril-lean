module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness.Defs

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness

open Silmaril.Isotope
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness

set_option backward.isDefEq.respectTransparency false in
theorem sound {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType}
    {R : LoweredRelation} (rules : Rules R Γ)
    {n : Nat} {β : BoundCtx SCType n} {a b : LetParIter.Tm ν Instr n} {A : SCType}
    {da : Parallel.Derivation Instr Γ β a A} {db : Parallel.Derivation Instr Γ β b A}
    (h : LetParIter.Equiv (⊥ : Bool) Γ da db) (γ : CtxDen Γ) (ρ : BoundDen β) :
    Related R γ ρ da db := by
  induction h with
  | refl d => exact (rules.equivalence _).refl _
  | symm _ ih => exact (rules.equivalence _).symm (ih ρ)
  | trans _ _ ih₁ ih₂ => exact (rules.equivalence _).trans (ih₁ ρ) (ih₂ ρ)
  | native da db witness => exact rules.native da db witness
  | rename r _ ih => exact rules.rename r _ _ ih
  | bsubst s hs _ ih => exact rules.bsubst s hs _ _ ih
  | op _ ih => exact rules.op (ih ρ)
  | let₁ _ _ ih₁ ih₂ => exact rules.let₁ (ih₁ ρ) (fun x => ih₂ (ρ, x))
  | pair _ _ ih₁ ih₂ => exact rules.pair (ih₁ ρ) (ih₂ ρ)
  | let₂ _ _ ih₁ ih₂ => exact rules.let₂ (ih₁ ρ) (fun x y => ih₂ ((ρ, x), y))
  | inl _ ih => exact rules.inl (ih ρ)
  | inr _ ih => exact rules.inr (ih ρ)
  | case _ _ _ ihe ihl ihr =>
      exact rules.case (ihe ρ) (fun x => ihl (ρ, x)) (fun y => ihr (ρ, y))
  | abort _ ih => exact rules.abort (ih ρ)
  | iter _ _ ihSeed ihBody => exact rules.iter (ihSeed ρ) (fun x => ihBody (ρ, x))
  | par _ _ ihLeft ihRight => exact rules.par (ihLeft ρ) (ihRight ρ)
  | swap da db => exact rules.swap da db
  | assoc da db dc => exact rules.assoc da db dc
  | purePair ha hb da db => exact rules.purePair ha hb da db
  | unitLeft da => exact rules.unitLeft da
  | unitRight da => exact rules.unitRight da
  | map da db df dg hf hg => exact rules.map da db df dg hf hg
  | parCaseLeft de he dl dr dp => exact rules.parCaseLeft de he dl dr dp
  | parCaseRight de he dl dr dp => exact rules.parCaseRight de he dl dr dp
  | letBeta da df ha => exact rules.letBeta da df ha
  | letEta da => exact rules.letEta da
  | iterFixpoint da df => exact rules.iterFixpoint da df
  | iterUniformity da dh hp df df' _ ihSquare =>
      exact rules.iterUniformity da dh hp df df' (fun x => ihSquare (ρ, x))
  | iterBind da df => exact rules.iterBind da df

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness

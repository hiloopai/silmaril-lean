module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.SequencingMachines
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Congruence
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.NonFeedback

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B C D : SCType}

theorem equivalent_bindLet {a : LetIter.LocallyNameless.Tm ν Instr n}
    {b c : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (ha : HasType Instr Γ β a A) (hb : HasType Instr Γ (.snoc β A) b B)
    (hc : HasType Instr Γ (.snoc β B) c C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ (.let₁ ha hb) hc) γ ρ).MutuallySimulates
      (lowerNative (.let₁ ha (.let₁ hb hc.underBinder)) γ ρ) := by
  simp only [lowerNative, lowerNative_underBinder]
  exact mutual_bind_assoc _ _ _

theorem equivalent_bindLetPair {e : LetIter.LocallyNameless.Tm ν Instr n}
    {c : LetIter.LocallyNameless.Tm ν Instr (n + 2)}
    {d : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e (product A B))
    (hc : HasType Instr Γ (.snoc (.snoc β A) B) c C) (hd : HasType Instr Γ (.snoc β C) d D)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ (.let₂ he hc) hd) γ ρ).MutuallySimulates
      (lowerNative (.let₂ he (.let₁ hc (hd.underBinder.underBinder))) γ ρ) := by
  have under (ab : value A × value B) (c : value C) :
      lowerNative ((hd.underBinder (X := A)).underBinder (X := B)) γ
        (((ρ, ab.1), ab.2), c) = lowerNative hd γ (ρ, c) :=
    (lowerNative_underBinder (X := B) (hd.underBinder (X := A)) γ (ρ, ab.1) ab.2 c).trans
      (lowerNative_underBinder (X := A) hd γ ρ ab.1 c)
  let p : Lowered (value A × value B) := lowerNative he γ ρ
  let next (ab : value A × value B) := lowerNative hc γ ((ρ, ab.1), ab.2)
  let last (c : value C) := lowerNative hd γ (ρ, c)
  let extended (ab : value A × value B) (c : value C) :=
    lowerNative ((hd.underBinder (X := A)).underBinder (X := B)) γ (((ρ, ab.1), ab.2), c)
  have h : (fun ab => (next ab).bind (extended ab)) = fun ab => (next ab).bind last :=
    funext fun ab => congrArg ((next ab).bind) (funext (under ab))
  change ((p.bind next).bind last).MutuallySimulates (p.bind fun ab => (next ab).bind (extended ab))
  exact (congrArg (fun k => ((p.bind next).bind last).MutuallySimulates (p.bind k)) h).mpr
    (mutual_bind_assoc p next last)

theorem equivalent_bindLetCase {e : LetIter.LocallyNameless.Tm ν Instr n}
    {l r d : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e (coprod A B))
    (hl : HasType Instr Γ (.snoc β A) l C) (hr : HasType Instr Γ (.snoc β B) r C)
    (hd : HasType Instr Γ (.snoc β C) d D) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ (.case he hl hr) hd) γ ρ).MutuallySimulates
      (lowerNative (.case he (.let₁ hl hd.underBinder) (.let₁ hr hd.underBinder)) γ ρ) := by
  simp only [lowerNative, lowerNative_underBinder]
  let p : Lowered (value A ⊕ value B) := lowerNative he γ ρ
  let next : value A ⊕ value B → Lowered (value C) := fun
    | .inl a => lowerNative hl γ (ρ, a)
    | .inr b => lowerNative hr γ (ρ, b)
  let last : value C → Lowered (value D) := fun c => lowerNative hd γ (ρ, c)
  have h : (fun e => (next e).bind last) = (fun
      | .inl a => (lowerNative hl γ (ρ, a)).bind last
      | .inr b => (lowerNative hr γ (ρ, b)).bind last) :=
    funext fun e => by cases e <;> rfl
  exact (congrArg (fun k => ((p.bind next).bind last).MutuallySimulates (p.bind k)) h).mp
    (mutual_bind_assoc p next last)

private theorem mutual_bind_map {A B C : Type} (p : Lowered A) (f : A → B) (next : B → Lowered C) :
    ((p.bind fun a => Lowered.returning (f a)).bind next).MutuallySimulates
      (p.bind fun a => next (f a)) :=
  mutual_trans (mutual_bind_assoc p _ next)
    (mutual_bind (mutual_refl p) fun a => mutual_bind_leftUnit (f a) next)

theorem equivalent_caseBetaL {e : LetIter.LocallyNameless.Tm ν Instr n}
    {l r : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e A) (hl : HasType Instr Γ (.snoc β A) l C)
    (hr : HasType Instr Γ (.snoc β B) r C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.case (.inl he) hl hr) γ ρ).MutuallySimulates (lowerNative (.let₁ he hl) γ ρ) :=
  mutual_bind_map (lowerNative he γ ρ) (Sum.inl (β := value B)) fun
    | .inl a => lowerNative hl γ (ρ, a)
    | .inr b => lowerNative hr γ (ρ, b)

theorem equivalent_caseBetaR {e : LetIter.LocallyNameless.Tm ν Instr n}
    {l r : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (he : HasType Instr Γ β e B) (hl : HasType Instr Γ (.snoc β A) l C)
    (hr : HasType Instr Γ (.snoc β B) r C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.case (.inr he) hl hr) γ ρ).MutuallySimulates (lowerNative (.let₁ he hr) γ ρ) :=
  mutual_bind_map (lowerNative he γ ρ) (Sum.inr (α := value A)) fun
    | .inl a => lowerNative hl γ (ρ, a)
    | .inr b => lowerNative hr γ (ρ, b)

theorem equivalent_pairBeta {a b : LetIter.LocallyNameless.Tm ν Instr n}
    {c : LetIter.LocallyNameless.Tm ν Instr (n + 2)}
    (ha : HasType Instr Γ β a A) (hb : HasType Instr Γ β b B)
    (hc : HasType Instr Γ (.snoc (.snoc β A) B) c C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₂ (.pair ha hb) hc) γ ρ).MutuallySimulates
      (lowerNative (.let₁ ha (.let₁ (hb.lift (B := A)) hc)) γ ρ) := by
  let p : Lowered (value A) := lowerNative ha γ ρ
  let q : Lowered (value B) := lowerNative hb γ ρ
  let pairWith (x : value A) := q.bind fun y => Lowered.returning (x, y)
  let body (xy : value A × value B) := lowerNative hc γ ((ρ, xy.1), xy.2)
  simp only [lowerNative, lowerNative_lift]
  exact mutual_trans (mutual_bind_assoc p pairWith body)
    (mutual_bind (mutual_refl p) fun x => mutual_bind_map q (fun y => (x, y)) body)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

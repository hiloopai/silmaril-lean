module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Thms
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Congruence
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.NonFeedback
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.SequencingMachines

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native
open Silmaril.Isotope.LetIter.LocallyNameless (Pure Tm)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType TypedSubst)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n k : Nat}
  {β : BoundCtx SCType n} {δ : BoundCtx SCType k}
  {σ : Fin n → Tm ν Instr k} {A B : SCType}

private theorem replacement_up (s : TypedSubst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen β) (ρ' : BoundDen δ)
    (h : ∀ i, (lowerNative (s i) γ ρ').MutuallySimulates
      (.returning (BoundDen.get ρ i))) (a : value A) (i : Fin (n + 1)) :
    (lowerNative ((s.up A) i) γ (ρ', a)).MutuallySimulates
      (.returning (BoundDen.get (β := .snoc β A) (ρ, a) i)) := by
  refine Fin.cases (mutual_refl _) (fun j => ?_) i
  change (lowerNative ((s j).lift (B := A)) γ (ρ', a)).MutuallySimulates
    (.returning (BoundDen.get ρ j))
  rw [lowerNative_lift]
  exact h j

set_option backward.isDefEq.respectTransparency false in
theorem lowerNative_bsubst {t : Tm ν Instr n} (d : HasType Instr Γ β t A)
    (s : TypedSubst (Γ := Γ) β δ σ) (γ : CtxDen Γ)
    (ρ : BoundDen β) (ρ' : BoundDen δ)
    (h : ∀ i, (lowerNative (s i) γ ρ').MutuallySimulates (.returning (BoundDen.get ρ i))) :
    (lowerNative (d.bsubst s) γ ρ').MutuallySimulates (lowerNative d γ ρ) := by
  induction d generalizing k δ with
  | fv => exact mutual_refl _
  | bv => exact h _
  | op _ ih => exact mutual_bind (ih s ρ ρ' h) (fun _ => mutual_refl _)
  | unit => exact mutual_refl _
  | let₁ _ _ ih jh =>
    exact mutual_bind (ih s ρ ρ' h) (fun a => jh (s.up _) (ρ, a) (ρ', a) (replacement_up s γ ρ ρ' h a))
  | pair _ _ ih jh =>
    exact mutual_bind (ih s ρ ρ' h) (fun _ =>
      mutual_bind (jh s ρ ρ' h) (fun _ => mutual_refl _))
  | let₂ _ _ ih jh =>
    exact mutual_bind (ih s ρ ρ' h) (fun ab => jh ((s.up _).up _) ((ρ, ab.1), ab.2)
      ((ρ', ab.1), ab.2) (replacement_up _ γ _ _ (replacement_up s γ ρ ρ' h ab.1) ab.2))
  | inl _ ih => exact mutual_bind (ih s ρ ρ' h) (fun _ => mutual_refl _)
  | inr _ ih => exact mutual_bind (ih s ρ ρ' h) (fun _ => mutual_refl _)
  | case _ _ _ ih lh rh =>
    exact mutual_bind (ih s ρ ρ' h) (fun
      | .inl a => lh (s.up _) (ρ, a) (ρ', a) (replacement_up s γ ρ ρ' h a)
      | .inr b => rh (s.up _) (ρ, b) (ρ', b) (replacement_up s γ ρ ρ' h b))
  | abort _ ih => exact mutual_bind (ih s ρ ρ' h) (fun e => nomatch e)
  | iter _ _ ih jh =>
    exact mutual_iterate (ih s ρ ρ' h)
      (fun a => jh (s.up _) (ρ, a) (ρ', a) (replacement_up s γ ρ ρ' h a))
  | sub _ _ ih => exact mutual_bind (ih s ρ ρ' h) (fun _ => mutual_refl _)

private theorem mutual_silentReturn {A : Type} (p : Lowered A)
    {len : Nat} {a : A} (h : p.machine.SilentReturn p.entry len a) :
    p.MutuallySimulates (.returning a) := by
  have eta : (p.bind Lowered.returning).MutuallySimulates p :=
    Machine.compare_return_extension (Machine.ControlIso.refl p.machine)
      (fun b => Machine.SilentReturn.returning b) p.entry
  exact mutual_trans ⟨eta.2, eta.1⟩ (mutual_bind_silentPrefix p Lowered.returning h)

theorem lowerNative_instantiate {a : Tm ν Instr n} {b : Tm ν Instr (n + 1)}
    (ha : HasType Instr Γ β a A) (hb : HasType Instr Γ (.snoc β A) b B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {len : Nat} {result : value A}
    (returned : (lowerNative ha γ ρ).machine.SilentReturn (lowerNative ha γ ρ).entry len result) :
    (lowerNative (hb.instantiate ha) γ ρ).MutuallySimulates (lowerNative hb γ (ρ, result)) := by
  let replacement : Fin (n + 1) → Tm ν Instr n := Fin.cases a fun i => .bv i
  let subst : TypedSubst (Γ := Γ) (.snoc β A) β replacement :=
    Fin.cases ha fun _ => .bv
  have values (i : Fin (n + 1)) : (lowerNative (subst i) γ ρ).MutuallySimulates
      (.returning (BoundDen.get (β := .snoc β A) (ρ, result) i)) :=
    Fin.cases (mutual_silentReturn _ returned) (fun _ => mutual_refl _) i
  exact lowerNative_bsubst hb subst γ (ρ, result) ρ values

theorem equivalent_letBeta {a : Tm ν Instr n} {b : Tm ν Instr (n + 1)}
    (hp : Pure (⊥ : Bool) a) (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b B) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative (.let₁ ha hb) γ ρ).MutuallySimulates (lowerNative (hb.instantiate ha) γ ρ) := by
  obtain ⟨_, _, returned⟩ := pure_lowerNative_silentReturn γ ρ ha hp
  have opened := lowerNative_instantiate ha hb γ ρ returned
  have bound := mutual_bind_silentPrefix (lowerNative ha γ ρ) (fun a => lowerNative hb γ (ρ, a)) returned
  exact mutual_trans bound ⟨opened.2, opened.1⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

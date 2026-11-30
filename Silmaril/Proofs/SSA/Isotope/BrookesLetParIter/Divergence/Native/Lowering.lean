module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {t : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}

set_option backward.isDefEq.respectTransparency false in
theorem lowerNative_nativeTyping (d : LetIter.LocallyNameless.Derivation Instr Γ β t A)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    lowerNative (LetParIter.nativeTyping d) γ ρ = lower (LetParIter.derivation d) γ ρ := by
  induction d with
  | let₁ _ _ iha ihb =>
    simp only [LetParIter.nativeTyping, LetParIter.derivation, lowerNative, lower, iha]
    exact congrArg _ (funext fun a => ihb (ρ, a))
  | let₂ _ _ iha ihb =>
    simp only [LetParIter.nativeTyping, LetParIter.derivation, lowerNative, lower, iha]
    exact congrArg _ (funext fun ab => ihb ((ρ, ab.1), ab.2))
  | case _ _ _ ihe ihl ihr =>
    simp only [LetParIter.nativeTyping, LetParIter.derivation, lowerNative, lower, ihe]
    apply congrArg _
    funext e
    cases e with
    | inl a => exact ihl (ρ, a)
    | inr b => exact ihr (ρ, b)
  | @iter _ _ _ _ S R _ _ iha ihb =>
    exact congrArg₂
      (fun (seed : Lowered (value S)) (body : value S → Lowered (value R ⊕ value S)) =>
        (⟨_, .inl seed.entry, seed.machine.iterateMachines
          (fun a => (body a).machine) (fun a => (body a).entry)⟩ : Lowered (value R)))
      (iha ρ) (funext fun a => ihb (ρ, a))
  | abort _ ih =>
    simp only [LetParIter.nativeTyping, LetParIter.derivation, lowerNative, lower, ih]
    rfl
  | _ => simp_all only [LetParIter.nativeTyping, LetParIter.derivation, lowerNative, lower]

private theorem completed_bind {A B : Type} (p : Lowered A) (next : A → Lowered B) :
    (p.bind next).completed = p.completed.bind (fun a => (next a).completed) := by
  unfold Lowered.completed Lowered.bind
  rw [Machine.completed_bind]
  simp only [Machine.completed_indexed]

theorem completed_lowerNative (d : HasType Instr Γ β t A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative d γ ρ).completed = denote (ε := Bool) (m := M) d γ ρ := by
  induction d with
  | fv h => exact Machine.completed_returning (CtxDen.lookup γ _ h)
  | bv => exact Machine.completed_returning (BoundDen.get ρ _)
  | unit => exact Machine.completed_returning ()
  | op ha ih =>
    simp only [lowerNative, denote, completed_bind, ih]
    congr 1
    funext a
    exact (Machine.completed_once (instruction _ a)).trans (instruction_completed _ a)
  | let₁ ha hb iha ihb =>
    simp only [lowerNative, denote, completed_bind, iha]
    congr 1
    funext a
    exact ihb (ρ, a)
  | pair ha hb iha ihb =>
    simp only [lowerNative, denote, completed_bind, iha, ihb]
    congr 1
    funext a
    congr 1
    funext b
    exact Machine.completed_returning (a, b)
  | let₂ ha hb iha ihb =>
    simp only [lowerNative, denote, completed_bind, iha]
    congr 1
    funext ab
    exact ihb ((ρ, ab.1), ab.2)
  | inl ha ih =>
    simp only [lowerNative, denote, completed_bind, ih]
    congr 1
    funext a
    exact Machine.completed_returning (Sum.inl a)
  | inr hb ih =>
    simp only [lowerNative, denote, completed_bind, ih]
    congr 1
    funext b
    exact Machine.completed_returning (Sum.inr b)
  | case he hl hr ihe ihl ihr =>
    simp only [lowerNative, denote, completed_bind, ihe]
    congr 1
    funext e
    cases e with
    | inl a => exact ihl (ρ, a)
    | inr b => exact ihr (ρ, b)
  | abort ha ih =>
    simp only [lowerNative, denote, completed_bind, ih]
    congr 1
    funext e
    exact Empty.elim e
  | @iter _ _ _ S _ R ha hb iha ihb =>
    calc
      _ = Parallel.evalIter (A := S) (B := R) (lowerNative ha γ ρ).completed
            (fun a => (lowerNative hb γ (ρ, a)).completed) :=
        completed_evalIterMachines (A := S) (B := R) _ _ _ _
      _ = _ := congrArg₂ (Parallel.evalIter (A := S) (B := R))
        (iha ρ) (funext fun a => ihb (ρ, a))
  | sub ha d ih =>
    simp only [lowerNative, denote, completed_bind, ih]
    congr 1
    funext a
    exact Machine.completed_returning (coerce d a)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

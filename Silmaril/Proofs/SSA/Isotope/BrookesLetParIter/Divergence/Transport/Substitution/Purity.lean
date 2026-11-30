module

public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Machine

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

private theorem pure_instruction {f : Instr} (h : IsPure (⊥ : Bool) f) (a : value (instrSrc f)) :
    (⟨_, none, Machine.once (instruction f a)⟩ : Lowered (value (instrTrg f))).SilentReturn
      (evalPure f h a) 1 := by
  cases f
  · exact once_pure a
  all_goals cases h

set_option backward.isDefEq.respectTransparency false in
theorem lower_pure {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
    {β : BoundCtx SCType n} {t : LetParIter.Tm ν Instr n} {A : SCType}
    (d : Parallel.Derivation Instr Γ β t A) (hp : Parallel.Pure (⊥ : Bool) t)
    (γ : CtxDen Γ) (ρ : BoundDen β) : ∃ a n, (lower d γ ρ).SilentReturn a n := by
  induction d with
  | fv h => exact ⟨_, 0, returning (CtxDen.lookup γ _ h)⟩
  | bv => exact ⟨_, 0, returning (BoundDen.get ρ _)⟩
  | unit => exact ⟨(), 0, returning ()⟩
  | op da ih =>
      cases hp with
      | op hf ha =>
          obtain ⟨a, _, h⟩ := ih ha ρ
          exact ⟨_, _, bind h (pure_instruction hf a)⟩
  | let₁ da db iha ihb =>
      cases hp with
      | let₁ ha hb =>
          obtain ⟨a, _, h⟩ := iha ha ρ
          obtain ⟨b, _, h'⟩ := ihb hb (ρ, a)
          exact ⟨b, _, bind h h'⟩
  | pair da db iha ihb =>
      cases hp with
      | pair ha hb =>
          obtain ⟨a, _, h⟩ := iha ha ρ
          obtain ⟨b, _, h'⟩ := ihb hb ρ
          exact ⟨(a, b), _, bind h (bind h' (returning (a, b)))⟩
  | let₂ da db iha ihb =>
      cases hp with
      | let₂ ha hb =>
          obtain ⟨p, _, h⟩ := iha ha ρ
          obtain ⟨b, _, h'⟩ := ihb hb ((ρ, p.1), p.2)
          exact ⟨b, _, bind h h'⟩
  | inl da ih =>
      cases hp with
      | inl ha =>
          obtain ⟨a, _, h⟩ := ih ha ρ
          exact ⟨Sum.inl a, _, bind h (returning (Sum.inl a))⟩
  | inr db ih =>
      cases hp with
      | inr hb =>
          obtain ⟨b, _, h⟩ := ih hb ρ
          exact ⟨Sum.inr b, _, bind h (returning (Sum.inr b))⟩
  | case de dl dr ihe ihl ihr =>
      cases hp with
      | case he hl hr =>
          obtain ⟨e, _, h⟩ := ihe he ρ
          cases e with
          | inl a =>
              obtain ⟨b, _, h'⟩ := ihl hl (ρ, a)
              exact ⟨b, _, bind h h'⟩
          | inr a =>
              obtain ⟨b, _, h'⟩ := ihr hr (ρ, a)
              exact ⟨b, _, bind h h'⟩
  | abort da ih =>
      cases hp with
      | abort ha =>
          obtain ⟨a, _, _⟩ := ih ha ρ
          exact a.elim
  | iter => cases hp
  | par da db iha ihb =>
      cases hp with
      | par ha hb =>
          obtain ⟨a, _, h⟩ := iha ha ρ
          obtain ⟨b, _, h'⟩ := ihb hb ρ
          exact ⟨(a, b), _, parallel h h'⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution

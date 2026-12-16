module

public import Silmaril.SSA.DataImplementation.Rules.Defs

/-! Frame a total implementation and cut its return against the translated continuation.
The proof for action congruence adapts ImplementationMaps to independent profiles. -/

public section

namespace SSA.Ref.DataImplementation.Proofs

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {J : Model 𝔸 T W} {D : EffAlg J} {U : Specs J}
  {Γ : Ctx T} {A B : T.Ty} {l : T.LTy} {L : LTyR J Γ l} {m : Mode}
  {c : Call J A B} {v w : Tm T .pure Γ A} {P Z : Assn J Γ} {Q : Assn J (B :: Γ)}
  {r s : RTm J (B :: Γ) l .reg} {a b : D.E Γ} {fr : Prop}

theorem typed (h : c.Correct U D fr v P Q a)
    (hr : Der U D (.reg m L.wk r (Q.star Z.wk) (D.wk b))) :
    Der U D (.reg m L (c.run v r) (P.star Z) (D.seq a b)) := by
  cases c with
  | keep f =>
    obtain ⟨_, e, rfl, rfl, rfl⟩ := h
    exact .op v e hr
  | code t => exact splice h.2 hr

theorem typedFresh (h : c.Correct U D fr v P Q a) (hf : fr)
    (hr : Der U D (.reg m L.wk r ((Q.star Z.wk).and Assn.fresh) (D.wk b))) :
    Der U D (.reg m L (c.run v r) (P.star Z) (D.seq a b)) := by
  cases c with
  | keep f =>
    obtain ⟨he, e, rfl, rfl, rfl⟩ := h
    exact .opFresh v e (he hf) hr
  | code _ => exact (h.1 hf).elim

private theorem single_subst (t : RTm J [A] (.arr B) .reg) (v : Tm T .pure Γ A) :
    (t.subst (argument (.var .z))).subst₁ v = t.subst (argument v) := by
  rw [RTm.subst₁, subst_comp, argument_comp]
  simp [Tm.subst, Subst.cons]

theorem congrCall (h : c.Correct U D fr v P Q a) (h' : c.Correct U D fr w P Q b)
    (hv : J.ValEq v w) (hr : Der U D (.eqReg L.wk r s (Q.star Z.wk))) :
    Der U D (.eqReg L (c.run v r) (c.run w s) (P.star Z)) := by
  cases c with
  | keep f =>
    obtain ⟨_, e, rfl, rfl, _⟩ := h
    exact .congOp e hv hr
  | code t =>
    have i := h.2.forgetReg
    have j := h'.2.forgetReg
    rw [← single_subst t v] at i
    rw [← single_subst t w] at j
    have eq := Der.rewrite _ (fun γ _ => hv γ) i j
    simp only [single_subst] at eq
    exact .congSletReg (.congLam hr) (.frameEq eq Z)

theorem exchange {N : T.Ty} (e : N = .base J.loc) (h : c.Exchange U D)
    {r : RTm J (B :: N :: Γ) l .reg}
    (hl : Der U D (.reg .part L (newAt e (c.run v.wk r)) P a))
    (hr : Der U D (.reg .part L (c.run v (newAt e (r.ren Ren.swap))) P b)) :
    Der U D (.eqReg L (newAt e (c.run v.wk r)) (c.run v (newAt e (r.ren Ren.swap))) P) := by
  subst N
  exact h v r hl hr

end SSA.Ref.DataImplementation.Proofs

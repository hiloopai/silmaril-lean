module

import Silmaril.SSA.KrishnaswamiRoTot.Generic.Thms

/-!
# A jump carrying an exact obligation token

Silmaril examples of **Neel Krishnaswami**'s concurrent calculus in *ssa-v2*
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

namespace SSA.V029ee33c.Client

open Designated Designated.Ref Nom SepAlg
open scoped ProdAlg

/-- Just the total jump, the invariant rule and consequence for substitution. -/
def jumpRules (b : Bool) (c : Ref.CRule) : Prop :=
  b = false ∧ (c = .stoup ∨ c = .app ∨ c = .roInvTot ∨ c = .conseq)

theorem deniesPartial : ¬ jumpRules false .roInv := by unfold jumpRules; decide

theorem permitsTotal : jumpRules false .roInvTot := by unfold jumpRules; decide

/-- The pre-decision-78 exclusion does not imply the new inversion hypothesis. -/
theorem notNoRo : ¬ Ref.CRule.NoRo jumpRules := fun h => h.2 permitsTotal

theorem totalIsStructural :
    Ref.CRule.roInvTot.isStr = true ∧ Ref.CRule.roInvTot.isGen = false ∧
    Ref.CRule.roInvTot.isEq = false ∧ ¬ Ref.CRule.NoDetRo .roInvTot ∧
    ¬ Ref.CRule.NoDetRoA1 .roInvTot := by decide

/-- Both rules can be allowed at true while `NoRo` holds. -/
theorem onlyTrue : Ref.CRule.NoRo (fun b _ => b = true) := ⟨by decide, by decide⟩

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W}
  {T : ThrModel I 𝒩} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  (𝓔 : Ref.CEffAlg T) {Γ : Ctx S} {ξ : Comp Γ} {A : S.Ty}

/-- The current exit accepts a value of type A, with no resource test. -/
def exitType (Γ : Ctx S) (A : S.Ty) : LTyR T.parts Γ (.arr A) :=
  .arr A .top (𝓔.fx (𝓔.one (Γ := Γ)))

theorem exitFree : Ref.LTyR.LocksetFree (exitType 𝓔 Γ A) := fun _ _ => NoLockset.univ

theorem jump (v : Tm S .pure ξ.ctx A) :
    Ref.CDerOn 𝒪 𝓔 Ax jumpRules (.reg .tot (exitType 𝓔 Γ A) (.app .stoup v) .top 𝓔.one) :=
  .app ⟨rfl, .inr (.inl rfl)⟩ .tot (.stoup ⟨rfl, .inl rfl⟩ .tot) v (𝓔.fx_one_le _)

/-- This invariant remembers the lockset O. The initial assertion has a witness. -/
theorem tokenEntry (γ : I.env Γ) (m : WithTop ℕ) (O : Finset ℕ) :
    (emp, Obs.obs m O) ∈ (((Assn.top.and (Designated.Ref.obsA T Γ m O)).star .emp).sat γ) := by
  rw [Designated.Ref.star_emp]
  exact ⟨trivial, rfl, rfl⟩

/-- With an environment and distinct locksets, the partial rule's premise fails. -/
theorem tokenReadsLockset (γ : I.env Γ) (m : WithTop ℕ) {O O' : Finset ℕ} (h : O ≠ O') :
    ¬ (Designated.Ref.obsA T Γ m O).LocksetFree :=
  CAssn.not_locksetFree_obsA γ m h

/-- Carry the precise token through the jump and account for the continuation effect. -/
theorem jumpToken (v : Tm S .pure ξ.ctx A) (m : WithTop ℕ) (O : Finset ℕ) (δ : 𝓔.E Γ) :
    Ref.CDerOn 𝒪 𝓔 Ax jumpRules
      (.reg .tot ((((exitType 𝓔 Γ A).and (Designated.Ref.obsA T Γ m O)).star .emp).seq (𝓔.fx δ))
        (.app .stoup v) ((Assn.top.and (Designated.Ref.obsA T Γ m O)).star .emp) (𝓔.seq 𝓔.one δ)) :=
  .roInvTot permitsTotal (jump 𝓔 v) (𝓔.pred_one .ro) (exitFree 𝓔) (Designated.Ref.obsA T Γ m O) .emp δ

/-- At every exit value the resulting assertion is exactly the remembered token. -/
theorem tokenExit (γ : T.parts.env Γ) (a : T.parts.lab (.arr A)) (m : WithTop ℕ)
    (O : Finset ℕ) (δ : 𝓔.E Γ) :
    ((((exitType 𝓔 Γ A).and (Designated.Ref.obsA T Γ m O)).star .emp).seq (𝓔.fx δ)).at γ a =
      (Designated.Ref.obsA T Γ m O).sat γ := by
  rw [LTyR.at_seq, LTyR.star_emp, LTyR.at_and]
  exact Set.univ_inter _

/-- Renaming or substituting the jump is valid even though `NoRo jumpRules` fails. -/
theorem substitute {j : Ref.CJudg T 𝓔} (h : Ref.CDerOn 𝒪 𝓔 Ax jumpRules j) (ht : j.IsTy)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : Ref.CDerOn 𝒪 𝓔 Ax jumpRules (j.subst σ) :=
  h.subst_typing ⟨rfl, .inr (.inr (.inr rfl))⟩
    (fun _ h => absurd h.2 (by decide)) (fun _ h => absurd h.2 (by decide)) ht σ

/-- Restriction back to the previous calculus can keep the partial rule. -/
theorem keepPartial {j : Ref.CJudg T 𝓔}
    (h : Ref.CDerOn 𝒪 𝓔 Ax (fun _ c => c ≠ .roInvTot) j) : Va743ddf4.Ref.CDer 𝒪 𝓔 Ax j :=
  (h.toPrevious (fun hT => hT rfl)).toCDer

end SSA.V029ee33c.Client

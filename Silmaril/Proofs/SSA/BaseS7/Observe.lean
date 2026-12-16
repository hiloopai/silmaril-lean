module

public import Silmaril.SSA.BaseStructure.Standard.Thms
public import Silmaril.SSA.RuleCorrespondence.Heap

/-! One-sided typing in Neel Krishnaswami's *ssa-v2*, base assertion calculus.
New Silmaril proofs for S7. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseS7.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard RuleCorrespondence SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

local notation "E" => HeapTypicality.effects N
local notation "G" => baseSpecs N
local macro "ok" : term => `(by unfold Regular; decide)

variable {T : Specs (model N)} {A : sig.Ty} {Q : Assn (model N) (A :: Γ)}
  {r : RTm (model N) (A :: Γ) l .reg}

private theorem obs_inv {c : Rule} (hc : c.isStr = false)
    (h : Step T E (On T E Regular) c (.reg m L (.observe A Q r) P ε)) :
    ∃ (e : Tm sig .pure Γ A) (F : Assn (model N) Γ) (δ : Fx),
      (∀ γ, (Q.fam γ).Functional) ∧ P = (Q.subst e).star F ∧ ε = Fx.one.both δ ∧
      On T E Regular (.reg m L.wk r (P.wk.and (Assn.eqTop e)) δ) := by
  cases h with
  | observe e hf h => exact ⟨e, _, _, hf, rfl, rfl, h⟩
  | _ => exact absurd hc (by decide)

private theorem obs_gen {ε : (HeapTypicality.effects N).E Γ} (s : Structural E) {t : RTm (model N) Γ l .reg}
    (h : GenReg T Regular (On T E Regular) m L t P ε) (w : Tm sig .pure Γ A)
    (ht : t = .observe A Q r) :
    Der T E (.reg m L (r.subst₁ w) (P.and ((Q.subst w).star .top)) ε) := by
  induction h generalizing A with
  | rule _ _ hc hs hm hl hp he =>
    subst_vars
    obtain ⟨e, F, δ, hf, rfl, rfl, hd⟩ := obs_inv hc hs
    refine .subEffectReg (.narrowReg (toMode_reg (beta_one s.values (ε := δ)
      (Q := Assn.eqTop e) w ?_ (.conseq (toDer hd) ?_)) hm) hl) ?_
    · rintro γ u ⟨hu, p, f, hw, _, hj⟩
      obtain ⟨q, g, hq, _, hk⟩ := hp γ hu
      exact hf γ (join_comm hj) (join_comm hk) hw hq
    · exact fun γ _ h => ⟨hp γ.1 h.1.1, h.2⟩
    · exact ⟨fun a => (he.1 a).2, fun a => (he.2.1 a).2, fun a => (he.2.2 a).2⟩
  | or _ _ hp ih ik =>
    refine .conseq (.or (ih w ht) (ik w ht)) ?_
    exact fun γ _ h => (hp γ h.1).imp (fun a => ⟨a, h.2⟩) (fun a => ⟨a, h.2⟩)
  | ex _ hp ih =>
    subst_vars
    have hd := ih (Q := Q.ren Ren.wk.lift) (r := r.ren Ren.wk.lift) w.wk rfl
    rw [subst₁_wk] at hd
    refine .conseq (.exReg hd) ?_
    rintro γ u ⟨hu, p, f, hw, ha, hj⟩
    obtain ⟨x, hx⟩ := hp γ hu
    refine ⟨x, hx, p, f, ?_, ha, hj⟩
    change p ∈ Q.sat ((model N).renEnv Ren.wk.lift ((γ, x), (model N).val w.wk (γ, x)))
    rwa [Model.renEnv_lift, Model.renEnv_wk, Model.val_wk']
  | bot hp => exact .conseq (.subEffectReg .bot (s.order.one_le _ _)) (fun γ _ h => hp γ h.1)

theorem observe (w : Tm sig .pure Γ A) (hf : ∀ γ, (Q.fam γ).Functional)
    (hp : P.Entails ((Q.subst w).star .top))
    (h : On T E NoInv (.reg m L (.observe A Q r) P ε)) :
    Der T E (.reg m L (r.subst₁ w) P ε) ∧ Der T E (.eqReg L (.observe A Q r) (r.subst₁ w) P) := by
  obtain ⟨s⟩ := heap_structural N
  have d := On.narrowReg (rules := Regular) ok (erase_reg h) (SubD.seq L .none)
  have a := obs_gen s (regular_gen s d) w rfl
  have b := Der.conseq (P' := P) a (fun γ _ x => ⟨x, hp γ x⟩)
  have c := toMode_reg (toDer h) (Mode.Below.part _)
  have e := Der.observeLaw w r hf hp c (toMode_reg b (Mode.Below.part _))
  exact ⟨.eqEffectReg b (.symmReg e) c, e⟩

end SSA.BaseS7.Proofs

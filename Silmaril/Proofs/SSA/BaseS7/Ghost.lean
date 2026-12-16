module

public import Silmaril.SSA.BaseStructure.Standard.Thms
public import Silmaril.SSA.RuleCorrespondence.Derived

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

variable {T : Specs (model N)} {u t : RTm (model N) Γ l .reg} {B : sig.Ty}

theorem skip_term {Δ : Ctx sig} (r : RTm (model N) Γ l .reg) (ρ : Ren Γ Δ) :
    (r.wk (A := B)).ren ρ.lift = (r.ren ρ).wk := by
  rw [← subst_ofRen, ← Subst.lift_ofRen, subst_wk, subst_ofRen]

theorem skip_pred {Δ : Ctx sig} (Q : Assn (model N) Γ) (ρ : Ren Γ Δ) :
    (Q.wk (A := B)).ren ρ.lift = (Q.ren ρ).wk := by
  apply Assn.ext
  rintro ⟨γ, x⟩
  change Q.sat ((model N).renEnv ρ.lift (γ, x)).1 = _
  rw [Model.renEnv_lift]
  rfl

@[expose] def rest (Q P : Assn (model N) Γ) : Assn (model N) Γ :=
  ⟨fun γ => {w | ∃ p z, p ∈ Q.sat γ ∧ z ∈ P.sat γ ∧ Join w p z},
    fun π γ _ ⟨p, z, hp, hz, hj⟩ =>
      ⟨π • p, π • z, Q.smul_mem π γ p hp, P.smul_mem π γ z hz, NomSepAlg.join_smul π hj⟩⟩

theorem loose (h : Der T E (.reg m L t P ε)) : Der T E (.reg m L t P Fx.none) :=
  .subEffectReg h (Fx.le_none ε)

theorem unbind (h : Der T E (.reg m L.wk (t.wk (A := .unit)) P.wk ε)) :
    Der T E (.reg m L t P ε) :=
  .conseq (.exReg (𝓔 := E) (ε := ε) h) (fun _ _ hw => ⟨PUnit.unit, hw⟩)

theorem unit_wk (s : Structural E) (h : Der T E (.reg m L t P ε)) :
    Der T E (.reg m L.wk (t.wk (A := .unit)) P.wk ε) :=
  weaken_nameFree s.values h .unit supp_punit

theorem inhale_inv {A : sig.Ty} {Q : Assn (model N) (A :: Γ)} {r : RTm (model N) (A :: Γ) l .reg}
    {c : Rule} (hc : c.isStr = false)
    (d : Step T E (On T E Regular) c (.reg m L (.inhale A Q r) P ε)) :
    ∃ δ : Fx, On T E Regular (.reg m L.wk r (Q.star P.wk) δ) := by
  cases d with
  | inhale h | inhaleTotal _ h => exact ⟨_, h⟩
  | _ => exact absurd hc (by decide)

theorem take_unit {ε : (HeapTypicality.effects N).E Γ}
    (h : GenReg T Regular (On T E Regular) m L u P ε) (Q : Assn (model N) Γ)
    (ht : u = .inhale .unit Q.wk t.wk) : Der T E (.reg m L t (Q.star P) Fx.none) := by
  induction h with
  | rule _ _ hc hs hm hl hp _ =>
    subst_vars
    obtain ⟨δ, hd⟩ := inhale_inv hc hs
    refine .narrowReg (toMode_reg (unbind (loose (.conseq (toDer hd) ?_))) hm) hl
    rintro γ _ ⟨q, f, hq, hf, hj⟩
    exact ⟨q, f, hq, hp γ.1 hf, hj⟩
  | or _ _ hp ih ik =>
    refine .conseq (.or (ih Q ht) (ik Q ht)) ?_
    rintro γ _ ⟨q, f, hq, hf, hj⟩
    exact (hp γ hf).imp (fun x => ⟨q, f, hq, x, hj⟩) (fun x => ⟨q, f, hq, x, hj⟩)
  | ex _ hp ih =>
    subst_vars
    have hd := ih (t := t.wk) Q.wk (by
      simp only [RTm.wk, RTm.ren, skip_pred, ← Assn.wk_eq_ren]
      exact congrArg _ (skip_term t Ren.wk))
    refine .conseq (.exReg (𝓔 := E) (ε := Fx.none) hd) ?_
    rintro γ _ ⟨q, f, hq, hf, hj⟩
    obtain ⟨x, hx⟩ := hp γ hf
    exact ⟨x, q, f, hq, hx, hj⟩
  | bot hp =>
    refine .conseq (loose .bot) ?_
    rintro γ _ ⟨_, _, _, h, _⟩
    exact (hp γ h).elim

/-- Invert both ways of typing the adjacent pair. The ordinary exhale
case needs a second generation, since the inhale may be structurally typed. -/
theorem exchange_inv (s : Structural E) (U V : Assn (model N) Γ) {c : Rule} (hc : c.isStr = false)
    (h : Step T E (On T E Regular) c
      (.reg m L (.exhale .unit U.wk (.inhale .unit V.wk.wk t.wk.wk)) P ε)) :
    ∃ F, P = U.star F ∧ Der T E (.reg m L t (V.star F) Fx.none) := by
  cases h with
  | exhale e _ d =>
    have x := take_unit (regular_gen s d) V.wk rfl
    exact ⟨_, rfl, unbind (.conseq x (fun _ _ ⟨p, f, hp, hf, hj⟩ => ⟨p, f, hp, ⟨hf, rfl⟩, hj⟩))⟩
  | refillTotal e _ _ d =>
    exact ⟨_, rfl, unbind (unbind (loose (.conseq (toDer d) (fun _ _ hw => ⟨hw, rfl⟩))))⟩
  | _ => exact absurd hc (by decide)

theorem exchange_wk (U V : Assn (model N) Γ) (r : RTm (model N) Γ l .reg) (B : sig.Ty) :
    (RTm.exhale .unit U.wk (.inhale .unit V.wk.wk r.wk.wk)).wk (A := B) =
      .exhale .unit U.wk.wk (.inhale .unit V.wk.wk.wk r.wk.wk.wk) := by
  change RTm.exhale _ (U.wk.ren Ren.wk.lift)
    (.inhale _ (V.wk.wk.ren Ren.wk.lift.lift) (r.wk.wk.ren Ren.wk.lift.lift)) = _
  rw [skip_pred, skip_pred, skip_pred, skip_term, skip_term, ← Assn.wk_eq_ren, ← Assn.wk_eq_ren]

private theorem havoc_gen {ε : (HeapTypicality.effects N).E Γ} (s : Structural E)
    (h : GenReg T Regular (On T E Regular) m L u P ε) (Q : Assn (model N) Γ)
    (ht : u = RTm.havoc Q t) : Der T E (.reg m L t P Fx.none) := by
  induction h with
  | rule _ _ hc hs hm hl hp _ =>
    subst_vars
    obtain ⟨F, rfl, hd⟩ := exchange_inv s Q Q hc hs
    exact .conseq (.narrowReg (toMode_reg hd hm) hl) hp
  | or _ _ hp ih ik => exact .conseq (.or (ih Q ht) (ik Q ht)) hp
  | ex _ hp ih =>
    subst_vars
    exact .conseq (.exReg (𝓔 := E) (ε := Fx.none) (ih Q.wk (exchange_wk Q Q t _))) hp
  | bot hp => exact .conseq (loose .bot) hp

theorem havoc (Q F : Assn (model N) Γ) (he : ∀ γ, (Q.sat γ).Subsingleton)
    (h : On T E NoInv (.reg m L (RTm.havoc Q t) (Q.star F) ε)) :
    Der T E (.reg m L t (Q.star F) ε) ∧ Der T E (.eqReg L (RTm.havoc Q t) t (Q.star F)) := by
  obtain ⟨s⟩ := heap_structural N
  have d := On.narrowReg (rules := Regular) ok (erase_reg h) (SubD.seq L .none)
  have a := havoc_gen s (regular_gen s d) Q rfl
  have b := toMode_reg (toDer h) (Mode.Below.part _)
  have e := Der.exhaleInhale t he b (toMode_reg a (Mode.Below.part _))
  exact ⟨.eqEffectReg a (.symmReg e) b, e⟩

theorem insert_havoc (Q F : Assn (model N) Γ) (he : ∀ γ, (Q.sat γ).Subsingleton)
    (h : Der T E (.reg m L t (Q.star F) ε)) :
    Der T E (.reg m L (RTm.havoc Q t) (Q.star F) ε) ∧ Der T E (.eqReg L (RTm.havoc Q t) t (Q.star F)) := by
  obtain ⟨s⟩ := heap_structural N
  have precise := (Silmaril.SSA.FixIgnores.precise_iff Q).mpr (fun γ _ _ _ _ _ a b _ _ => he γ a b)
  have swap : Q.star F = F.star Q := by
    ext γ w
    constructor <;> rintro ⟨a, b, ha, hb, hj⟩ <;> exact ⟨b, a, hb, ha, join_comm hj⟩
  have x := ResourceLaws.havoc_typed s.values precise (swap ▸ h)
  rw [← swap] at x
  have y := toMode_reg h (Mode.Below.part _)
  have e := Der.exhaleInhale t he (toMode_reg x (Mode.Below.part _)) y
  exact ⟨.eqEffectReg x e y, e⟩

theorem strip_havoc (Q : Assn (model N) Γ) (h : On T E NoInv (.reg m L (RTm.havoc Q t) P ε)) :
    Der T E (.reg m L t P Fx.none) := by
  obtain ⟨s⟩ := heap_structural N
  have d := On.narrowReg (rules := Regular) ok (erase_reg h) (SubD.seq L .none)
  exact havoc_gen s (regular_gen s d) Q rfl

theorem absorb (Q U : Assn (model N) Γ) (he : Q.Entails U)
    (hd : ∀ γ, ((U.wk (A := .unit)).fam γ).Determinate)
    (h : On T E NoInv (.reg m L (RTm.havoc Q (RTm.havoc U t)) P ε)) :
    Der T E (.reg m L (RTm.havoc U t) P ε) ∧
    Der T E (.eqReg L (RTm.havoc Q (RTm.havoc U t)) (RTm.havoc U t) P) := by
  have x := strip_havoc Q h
  have y := toMode_reg (toDer h) (Mode.Below.part _)
  have e := Der.havocAbsorb he hd y (toMode_reg x (Mode.Below.part _))
  exact ⟨.eqEffectReg x (.symmReg e) y, e⟩

theorem strip_cell (Q : Assn (model N) Γ) (rule : HeapRule P (RTm.havoc Q t) t)
    (h : On G E NoInv (.reg m L (RTm.havoc Q t) P ε)) :
    Der G E (.reg m L t P ε) ∧ Der G E (.eqReg L (RTm.havoc Q t) t P) := by
  have x := strip_havoc Q h
  have e := derive rule (toDer h) x
  exact ⟨.eqEffectReg x (.symmReg e) (toMode_reg (toDer h) (Mode.Below.part _)), e⟩

end SSA.BaseS7.Proofs

module

public import Silmaril.SSA.BaseS7.Defs
import Silmaril.Proofs.SSA.BaseS7.Ghost
import Silmaril.Proofs.SSA.BaseS7.Projection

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

variable {T : Specs (model N)} {u t : RTm (model N) Γ l .reg} {A : sig.Ty}

/-- If the remaining program starts with another inhale, it may have
borrowed the exhale's room. We may change the earlier witness while
keeping this next inhale's entire family fixed. -/
private def Flexible (Q : Assn (model N) Γ) : RTm (model N) Γ l .reg → Prop
  | .inhale B U _ => ∀ γ w, ∃ δ p z, p ∈ Q.sat δ ∧ Join w p z ∧
      ∀ x : (model N).ty B, U.sat (δ, x) = U.sat (γ, x)
  | _ => True

private theorem flex_wk (Q : Assn (model N) Γ) (h : Flexible Q t) (A : sig.Ty) :
    Flexible Q.wk (t.wk (A := A)) := by
  cases t <;> try exact trivial
  rintro ⟨γ, x⟩ w
  obtain ⟨δ, p, z, hp, hj, he⟩ := h γ w
  refine ⟨(δ, x), p, z, hp, hj, fun y => ?_⟩
  simp only [Assn.ren, Assn.map]
  rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk, Model.renEnv_wk]
  exact he y

private theorem flexible (Q : Assn (model N) (A :: Γ)) (ha : Q.Avail) : Flexible Q t.wk := by
  cases t <;> try exact trivial
  rintro ⟨γ, x⟩ w
  obtain ⟨y, p, hp, z, hj⟩ := ha γ w
  refine ⟨(γ, y), p, z, hp, hj, fun b => ?_⟩
  simp only [Assn.ren, Assn.map]
  rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk, Model.renEnv_wk]

private def rest (Q P : Assn (model N) Γ) : Assn (model N) Γ :=
  ⟨fun γ => {w | ∃ p z, p ∈ Q.sat γ ∧ z ∈ P.sat γ ∧ Join w p z},
    fun π γ _ ⟨p, z, hp, hz, hj⟩ =>
      ⟨π • p, π • z, Q.smul_mem π γ p hp, P.smul_mem π γ z hz, NomSepAlg.join_smul π hj⟩⟩

private theorem give_step (Q : Assn (model N) Γ) {r : RTm (model N) (.unit :: Γ) l .reg}
    {c : Rule} (hc : c.isStr = false) (h : Step T E (On T E Regular) c (.reg m L (.exhale .unit Q.wk r) P ε))
    (hf : Flexible Q.wk r) :
    ∃ F, P = Q.star F ∧ (∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) ∧
      Der T E (.reg m L.wk r F.wk Fx.none) := by
  cases h with
  | exhale e hd d => exact ⟨_, rfl, hd, loose (.conseq (toDer d) (fun _ _ x => ⟨x, rfl⟩))⟩
  | refillTotal e hd hr d =>
    refine ⟨_, rfl, hd, loose (.inhaleTotal (𝓔 := E) (ε := Fx.none) ?_
      (.conseq (loose (toDer d)) (fun _ _ x => ⟨x, rfl⟩)))⟩
    intro γ w
    obtain ⟨δ, p, z, hp, hj, he⟩ := hf γ w
    obtain ⟨x, q, hq, y, hy⟩ := hr δ p hp w z hj
    exact ⟨x, q, he x ▸ hq, y, hy⟩
  | _ => exact absurd hc (by decide)

private theorem give_unit {ε : (HeapTypicality.effects N).E Γ}
    (h : GenReg T Regular (On T E Regular) m L u P ε) (Q : Assn (model N) Γ)
    (ht : u = .exhale .unit Q.wk t.wk) (hf : Flexible Q t) :
    Der T E (.reg m L t (rest Q P) Fx.none) := by
  induction h with
  | rule _ _ hc hs hm hl hp _ =>
    subst_vars
    obtain ⟨F, rfl, hd, d⟩ := give_step Q hc hs (flex_wk Q hf .unit)
    refine .conseq (.narrowReg (toMode_reg (unbind d) hm) hl) ?_
    rintro γ w ⟨p, z, hq, hz, hj⟩
    obtain ⟨b, f, hb, hF, hk⟩ := hp γ hz
    have eq := hd γ (a₁ := PUnit.unit) (a₂ := PUnit.unit) hj (join_comm hk) hq hb
    rwa [eq.2]
  | or _ _ hp ih ik =>
    refine .conseq (.or (ih Q ht hf) (ik Q ht hf)) ?_
    rintro γ _ ⟨p, z, hq, hz, hj⟩
    exact (hp γ hz).imp (fun x => ⟨p, z, hq, x, hj⟩) (fun x => ⟨p, z, hq, x, hj⟩)
  | ex _ hp ih =>
    subst_vars
    have d := ih (t := t.wk) Q.wk (by
      simp only [RTm.wk, RTm.ren, skip_pred, ← Assn.wk_eq_ren]
      exact congrArg _ (skip_term t Ren.wk)) (flex_wk Q hf _)
    refine .conseq (.exReg (𝓔 := E) (ε := Fx.none) d) ?_
    rintro γ _ ⟨p, z, hq, hz, hj⟩
    obtain ⟨x, hx⟩ := hp γ hz
    exact ⟨x, p, z, hq, hx, hj⟩
  | bot hp =>
    refine .conseq (loose .bot) ?_
    rintro γ _ ⟨_, _, _, hz, _⟩
    exact (hp γ hz).elim

private theorem cancel_gen {ε : (HeapTypicality.effects N).E Γ} (s : Structural E)
    (h : GenReg T Regular (On T E Regular) m L u P ε) (Q : Assn (model N) (A :: Γ)) (ha : Q.Avail)
    (ht : u = .inhale A Q (.exhale .unit Q.wk t.wk.wk)) : Der T E (.reg m L t P Fx.none) := by
  induction h generalizing A with
  | rule _ _ hc hs hm hl hp _ =>
    subst_vars
    obtain ⟨δ, hd⟩ := inhale_inv hc hs
    have d := give_unit (regular_gen s hd) Q rfl (flexible Q ha)
    refine .conseq (.narrowReg (toMode_reg (.exReg (𝓔 := E) (ε := Fx.none) d) hm) hl) ?_
    intro γ w hw
    obtain ⟨x, p, hq, z, hj⟩ := ha γ w
    exact ⟨x, p, z, hq, ⟨p, w, hq, hp γ hw, join_comm hj⟩, hj⟩
  | or _ _ hp ih ik => exact .conseq (.or (ih Q ha ht) (ik Q ha ht)) hp
  | ex _ hp ih =>
    subst_vars
    refine .conseq (.exReg (𝓔 := E) (ε := Fx.none) (ih (Q.ren Ren.wk.lift) ?_ ?_)) hp
    · rintro ⟨γ, x⟩ w
      obtain ⟨y, p, hq, z, hj⟩ := ha γ w
      refine ⟨y, p, ?_, z, hj⟩
      change p ∈ Q.sat ((model N).renEnv Ren.wk.lift ((γ, x), y))
      rwa [Model.renEnv_lift, Model.renEnv_wk]
    · change RTm.inhale _ _ (.exhale _ (Q.wk.ren Ren.wk.lift.lift) (t.wk.wk.ren Ren.wk.lift.lift)) = _
      rw [skip_pred, skip_term, skip_term]
  | bot hp => exact .conseq (loose .bot) hp

variable (Q : Assn (model N) (A :: Γ)) (ha : Q.Avail)
  (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)

include ha hd in
theorem cancel (h : On T E NoInv (.reg m L (.inhale A Q (.exhale .unit Q.wk t.wk.wk)) P ε)) :
    Der T E (.reg m L t P ε) ∧ Der T E (.eqReg L (.inhale A Q (.exhale .unit Q.wk t.wk.wk)) t P) := by
  obtain ⟨s⟩ := heap_structural N
  have d := On.narrowReg (rules := Regular) ok (erase_reg h) (SubD.seq L .none)
  have a := cancel_gen s (regular_gen s d) Q ha rfl
  have b := toMode_reg (toDer h) (Mode.Below.part _)
  have e := Der.inhaleExhale t ha hd b (toMode_reg a (Mode.Below.part _))
  exact ⟨.eqEffectReg a (.symmReg e) b, e⟩

include ha hd in
theorem insert (h : On T E NoInv (.reg m L t P ε)) :
    Der T E (.reg m L (.inhale A Q (.exhale .unit Q.wk t.wk.wk)) P ε) ∧
    Der T E (.eqReg L (.inhale A Q (.exhale .unit Q.wk t.wk.wk)) t P) := by
  obtain ⟨s⟩ := heap_structural N
  have d := On.narrowReg (rules := Regular) ok (erase_reg h) (SubD.seq L .none)
  have body := unit_wk s (toDer (regular_wk s d trivial A))
  have e : Der T E (.reg m L.wk (.exhale .unit Q.wk t.wk.wk) (Q.star P.wk) Fx.none) :=
    loose (.exhale (𝓔 := E) (ε := Fx.none) .unit hd (.conseq body (fun _ _ x => x.1)))
  have a : Der T E (.reg m L (.inhale A Q (.exhale .unit Q.wk t.wk.wk)) P Fx.none) := by
    cases m with
    | part => exact loose (.inhale (𝓔 := E) (ε := Fx.none) e)
    | tot => exact loose (.inhaleTotal (𝓔 := E) (ε := Fx.none) ha e)
  have b := toMode_reg (toDer h) (Mode.Below.part _)
  have eq := Der.inhaleExhale t ha hd (toMode_reg a (Mode.Below.part _)) b
  exact ⟨.eqEffectReg a eq b, eq⟩

end SSA.BaseS7.Proofs

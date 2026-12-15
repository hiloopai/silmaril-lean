module

public import Silmaril.SSA.Krishnaswami.Model.Transport.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Transport.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w' w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} {K' : IndexedElgotFreyd.{w'} V}
  (I : Interp S K) (e : K.toIndexedFreyd.Equiv K'.toIndexedFreyd)

theorem proof_map_var : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → HEq ((I.map e).var x) (I.var x)
  | _ :: Γ, _, .z => HEqC.snd (I.map_ctx e Γ) rfl
  | _ :: Γ, _, .s x =>
    HEqC.comp (HEqC.tensor_eq (I.map_ctx e Γ) rfl) (I.map_ctx e Γ) rfl
      (HEqC.fst (I.map_ctx e Γ) rfl) (proof_map_var x)

/-- Congruence for heterogeneous equality between the two interpretations. -/
local macro "heq_map" : tactic => `(tactic| repeat' first
  | assumption
  | exact Interp.map_ctx _ _ _
  | exact Interp.proof_map_var _ _ _
  | apply HEqC.tensor_eq
  | apply HEqC.sum_eq
  | apply IndexedFreyd.pure_heq
  | apply IndexedFreyd.reidx_heq
  | apply IndexedFreyd.bind_heq
  | apply IndexedFreyd.case_heq
  | apply IndexedFreyd.abort_heq
  | apply IndexedElgotFreyd.iter_heq
  | apply HEqC.comp
  | apply HEqC.lift
  | apply HEqC.id
  | apply HEqC.toUnit
  | apply HEqC.fst
  | apply HEqC.snd
  | apply HEqC.inl
  | apply HEqC.inr
  | apply HEqC.case
  | apply HEqC.abort
  | apply HEqC.whiskerRight
  | apply HEqC.whiskerLeft
  | rfl)

theorem proof_map_interpP : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    HEq ((I.map e).interpP v) (I.interpP v)
  | _, _, .var x => by simp only [interpP]; exact I.proof_map_var e x
  | _, _, .pop p v => by
    have ih := proof_map_interpP v
    simp only [interpP]; heq_map
  | _, _, .let_ v w => by
    have ih₁ := proof_map_interpP v
    have ih₂ := proof_map_interpP w
    simp only [interpP]; heq_map
  | _, _, .unit => by simp only [interpP]; heq_map
  | _, _, .pair v w => by
    have ih₁ := proof_map_interpP v
    have ih₂ := proof_map_interpP w
    simp only [interpP]; heq_map
  | _, _, .letpair v w => by
    have ih₁ := proof_map_interpP v
    have ih₂ := proof_map_interpP w
    simp only [interpP]; heq_map
  | _, _, .inl v => by
    have ih := proof_map_interpP v
    simp only [interpP]; heq_map
  | _, _, .inr v => by
    have ih := proof_map_interpP v
    simp only [interpP]; heq_map
  | _, _, .case v w₁ w₂ => by
    have ih := proof_map_interpP v
    have ih₁ := proof_map_interpP w₁
    have ih₂ := proof_map_interpP w₂
    simp only [interpP]; heq_map
  | _, _, .abort v => by
    have ih := proof_map_interpP v
    simp only [interpP]; heq_map

variable (he : ∀ {Δ A B : V} (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)), e.fwd (K.iter g) = K'.iter (e.fwd g))

include he in
theorem proof_map_interp {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((I.map e).interp a) (e.fwd (I.interp a)) := by
  induction a with
  | var x => simp only [interp]; rw [e.fwd_pure]; heq_map
  | pop p a ih => simp only [interp]; rw [e.fwd_bind, e.fwd_pure]; heq_map
  | eop f a ih => simp only [interp]; rw [e.fwd_bind, e.fwd_reidx]; heq_map
  | let_ a b iha ihb => simp only [interp]; rw [e.fwd_bind]; heq_map
  | unit => simp only [interp]; rw [e.fwd_pure]; heq_map
  | pair a b iha ihb =>
    simp only [interp]; rw [e.fwd_bind, e.fwd_bind, e.fwd_reidx, e.fwd_pure]; heq_map
  | letpair a c iha ihc => simp only [interp]; rw [e.fwd_bind, e.fwd_reidx]; heq_map
  | inl a ih => simp only [interp]; rw [e.fwd_bind, e.fwd_pure]; heq_map
  | inr a ih => simp only [interp]; rw [e.fwd_bind, e.fwd_pure]; heq_map
  | case a b c iha ihb ihc => simp only [interp]; rw [e.fwd_bind, e.fwd_case]; heq_map
  | abort a ih => simp only [interp]; rw [e.fwd_bind, e.fwd_abort]; heq_map
  | iter a b iha ihb => simp only [interp]; rw [e.fwd_bind, he]; heq_map

include he in
theorem proof_map_interpL {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    HEq ((I.map e).interpL u) (I.mapL e P (I.interpL u)) := by
  induction u with
  | stoup => simp only [interpL, mapL]; rw [e.fwd_pure]; heq_map
  | fst t ih => simp only [interpL, mapL] at ih ⊢; rw [e.fwd_reidx]; heq_map
  | snd t ih => simp only [interpL, mapL] at ih ⊢; rw [e.fwd_reidx]; heq_map
  | pair t s iht ihs => simp only [interpL, mapL] at iht ihs ⊢; rw [e.fwd_case]; heq_map
  | top => simp only [interpL, mapL]; rw [e.fwd_abort]; heq_map
  | lam r ih => simp only [interpL, mapL] at ih ⊢; exact ih
  | fix s t ihs iht =>
    simp only [interpL, mapL] at ihs iht ⊢
    rw [e.fwd_bind, e.fwd_reidx, he]; heq_map
  | app t v ih =>
    have hv := I.proof_map_interpP e v
    simp only [interpL, mapL] at ih ⊢; rw [e.fwd_reidx]; heq_map
  | let_ v r ih =>
    have hv := I.proof_map_interpP e v
    simp only [interpL, mapL] at ih ⊢; rw [e.fwd_reidx]; heq_map
  | op f v r ih =>
    have hv := I.proof_map_interpP e v
    simp only [interpL, mapL] at ih ⊢
    rw [e.fwd_bind, e.fwd_reidx]; heq_map
  | letpair v r ih =>
    have hv := I.proof_map_interpP e v
    simp only [interpL, mapL] at ih ⊢; rw [e.fwd_reidx]; heq_map
  | case v r₁ r₂ ih₁ ih₂ =>
    have hv := I.proof_map_interpP e v
    simp only [interpL, mapL] at ih₁ ih₂ ⊢
    rw [e.fwd_reidx, e.fwd_case]; heq_map
  | abort v =>
    have hv := I.proof_map_interpP e v
    simp only [interpL, mapL]; rw [e.fwd_reidx, e.fwd_abort]; heq_map
  | @slet Γ L M P t u iht ihu =>
    cases P with
    | lab N =>
      simp only [interpL, mapL, sbind] at iht ihu ⊢
      rw [e.fwd_bind, e.fwd_reidx]; heq_map
    | reg =>
      simp only [interpL, mapL, sbind] at iht ihu ⊢
      rw [e.fwd_bind]; heq_map

end Interp

end SSA

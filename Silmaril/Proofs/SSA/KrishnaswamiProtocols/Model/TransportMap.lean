module

public import Silmaril.SSA.KrishnaswamiProtocols.Model.TransportMap.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/TransportMap.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

universe w' w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} {K' : IndexedElgotFreyd.{w'} V}
  (I : Interp S K) (m : K.toIndexedFreyd.Map K'.toIndexedFreyd)

theorem proof_along_var : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → HEq ((I.along m).var x) (I.var x)
  | _ :: Γ, _, .z => HEqC.snd (I.along_ctx m Γ) rfl
  | _ :: Γ, _, .s x =>
    HEqC.comp (HEqC.tensor_eq (I.along_ctx m Γ) rfl) (I.along_ctx m Γ) rfl
      (HEqC.fst (I.along_ctx m Γ) rfl) (proof_along_var x)

/-- Congruence for heterogeneous equality between the two interpretations. -/
local macro "heq_along" : tactic => `(tactic| repeat' first
  | assumption
  | exact Interp.along_ctx _ _ _
  | exact Interp.proof_along_var _ _ _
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

theorem proof_along_interpP : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    HEq ((I.along m).interpP v) (I.interpP v)
  | _, _, .var x => by simp only [interpP]; exact I.proof_along_var m x
  | _, _, .pop p v => by
    have ih := proof_along_interpP v
    simp only [interpP]; heq_along
  | _, _, .let_ v w => by
    have ih₁ := proof_along_interpP v
    have ih₂ := proof_along_interpP w
    simp only [interpP]; heq_along
  | _, _, .unit => by simp only [interpP]; heq_along
  | _, _, .pair v w => by
    have ih₁ := proof_along_interpP v
    have ih₂ := proof_along_interpP w
    simp only [interpP]; heq_along
  | _, _, .letpair v w => by
    have ih₁ := proof_along_interpP v
    have ih₂ := proof_along_interpP w
    simp only [interpP]; heq_along
  | _, _, .inl v => by
    have ih := proof_along_interpP v
    simp only [interpP]; heq_along
  | _, _, .inr v => by
    have ih := proof_along_interpP v
    simp only [interpP]; heq_along
  | _, _, .case v w₁ w₂ => by
    have ih := proof_along_interpP v
    have ih₁ := proof_along_interpP w₁
    have ih₂ := proof_along_interpP w₂
    simp only [interpP]; heq_along
  | _, _, .abort v => by
    have ih := proof_along_interpP v
    simp only [interpP]; heq_along

variable (he : ∀ {Δ A B : V} (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)), m.fwd (K.iter g) = K'.iter (m.fwd g))

include he in
theorem proof_along_interp {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((I.along m).interp a) (m.fwd (I.interp a)) := by
  induction a with
  | var x => simp only [interp]; rw [m.fwd_pure]; heq_along
  | pop p a ih => simp only [interp]; rw [m.fwd_bind, m.fwd_pure]; heq_along
  | eop f a ih => simp only [interp]; rw [m.fwd_bind, m.fwd_reidx]; heq_along
  | let_ a b iha ihb => simp only [interp]; rw [m.fwd_bind]; heq_along
  | unit => simp only [interp]; rw [m.fwd_pure]; heq_along
  | pair a b iha ihb =>
    simp only [interp]; rw [m.fwd_bind, m.fwd_bind, m.fwd_reidx, m.fwd_pure]; heq_along
  | letpair a c iha ihc => simp only [interp]; rw [m.fwd_bind, m.fwd_reidx]; heq_along
  | inl a ih => simp only [interp]; rw [m.fwd_bind, m.fwd_pure]; heq_along
  | inr a ih => simp only [interp]; rw [m.fwd_bind, m.fwd_pure]; heq_along
  | case a b c iha ihb ihc => simp only [interp]; rw [m.fwd_bind, m.fwd_case]; heq_along
  | abort a ih => simp only [interp]; rw [m.fwd_bind, m.fwd_abort]; heq_along
  | iter a b iha ihb => simp only [interp]; rw [m.fwd_bind, he]; heq_along

include he in
theorem proof_along_interpL {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    HEq ((I.along m).interpL u) (I.alongL m P (I.interpL u)) := by
  induction u with
  | stoup => simp only [interpL, alongL]; rw [m.fwd_pure]; heq_along
  | fst t ih => simp only [interpL, alongL] at ih ⊢; rw [m.fwd_reidx]; heq_along
  | snd t ih => simp only [interpL, alongL] at ih ⊢; rw [m.fwd_reidx]; heq_along
  | pair t s iht ihs => simp only [interpL, alongL] at iht ihs ⊢; rw [m.fwd_case]; heq_along
  | top => simp only [interpL, alongL]; rw [m.fwd_abort]; heq_along
  | lam r ih => simp only [interpL, alongL] at ih ⊢; exact ih
  | fix s t ihs iht =>
    simp only [interpL, alongL] at ihs iht ⊢
    rw [m.fwd_bind, m.fwd_reidx, he]; heq_along
  | app t v ih =>
    have hv := I.proof_along_interpP m v
    simp only [interpL, alongL] at ih ⊢; rw [m.fwd_reidx]; heq_along
  | let_ v r ih =>
    have hv := I.proof_along_interpP m v
    simp only [interpL, alongL] at ih ⊢; rw [m.fwd_reidx]; heq_along
  | op f v r ih =>
    have hv := I.proof_along_interpP m v
    simp only [interpL, alongL] at ih ⊢
    rw [m.fwd_bind, m.fwd_reidx]; heq_along
  | letpair v r ih =>
    have hv := I.proof_along_interpP m v
    simp only [interpL, alongL] at ih ⊢; rw [m.fwd_reidx]; heq_along
  | case v r₁ r₂ ih₁ ih₂ =>
    have hv := I.proof_along_interpP m v
    simp only [interpL, alongL] at ih₁ ih₂ ⊢
    rw [m.fwd_reidx, m.fwd_case]; heq_along
  | abort v =>
    have hv := I.proof_along_interpP m v
    simp only [interpL, alongL]; rw [m.fwd_reidx, m.fwd_abort]; heq_along
  | @slet Γ L M P t u iht ihu =>
    cases P with
    | lab N =>
      simp only [interpL, alongL, sbind] at iht ihu ⊢
      rw [m.fwd_bind, m.fwd_reidx]; heq_along
    | reg =>
      simp only [interpL, alongL, sbind] at iht ihu ⊢
      rw [m.fwd_bind]; heq_along

end Interp

end SSA

module

public import Silmaril.SSA.SignatureRestriction.RA.Typed.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.RA.Typed.Thms

/-! Naturality at annotated regions and labels, including designation-preserving contractions. -/

public section

namespace SSA.SignatureRestriction.Viewed.Proofs

open Nom Designated.Ref

variable {𝔸 W Mem : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  {h : Sig.Hom s t} {I : Designated.Ref.Model 𝔸 C W}
  (p : SignatureTransport.Restriction h I B) (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy}

local notation "env" => envEq (𝔸 := 𝔸) h I.base
local notation "exitEq" => labEq (𝔸 := 𝔸) h I.base
local notation "hb" => actionReplies h I p.flip p.loc

/-- Both modes of the overlay's typing test. No condition on the grade map. -/
theorem judgment_safe_iff (R : RAV.Over I.Mt Mem) {E : CEffAlg (p.thread T)} {G : CEffAlg T}
    (u : ∀ {Δ : Ctx s}, E.E Δ → G.E (h.ctx Δ)) (j : CJudg (p.thread T) E) :
    CJudg.RSafe R ((p.annotations T).image u j) ↔ CJudg.RSafe (restricted p R) j := by
  rw [CJudg.rSafe_iff, CJudg.rSafe_iff]
  exact SignatureRestriction.judgment_safe_iff h I p.flip p.loc T u j

variable {M : Machine 𝔸 (I.sig.withView 𝔸) Mem} (hE : M.Equivariant)
include hE

theorem scheduled_tree {X Y : NomCat.{0,0} 𝔸} (e : X = Y) {c : (p.thread T).Tr X}
    (hc : ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) c) :
    ScheduledAt p T M e c (tree hb e c) := by
  cases e
  obtain ⟨D, hs⟩ := hc
  have r := RAV.PRelab.init (t := Tree.forget c) (hf := hb) ⟨D, Tree.forget_supports hs⟩
  rw [← Tree.forget_relabel] at r
  exact scheduled hE r

/-- All inputs, including those that fault. The viewed machine need not admit an SC overlay. -/
theorem scheduled_reg (r : CTm (p.thread T) Γ ξ L .reg) (γ : p.model.env Γ) :
    ScheduledAt p T M (exitEq L) (r.den γ)
      (((p.annotations T).term r).den (elem (env Γ) γ)) := by
  erw [← den h I p.flip p.loc T r γ]
  exact scheduled_tree p T hE (exitEq L) ⟨supp γ, r.supports_den γ⟩

theorem scheduled_lab {K : s.LTy} (r : CTm (p.thread T) Γ ξ L (.lab K)) (γ : p.model.env Γ)
    (a : p.model.lab K) :
    ScheduledAt p T M (exitEq L) (r.den γ a)
      (((p.annotations T).term r).den (elem (env Γ) γ) (elem (exitEq K) a)) := by
  erw [← den h I p.flip p.loc T r γ a]
  exact scheduled_tree p T hE (exitEq L) ⟨_, lab_support h I p.flip p.loc T r γ a subset_rfl⟩

end SSA.SignatureRestriction.Viewed.Proofs

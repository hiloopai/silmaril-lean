module

public import Silmaril.SSA.SignatureRestriction.Execution.Defs

/-! X4 on the closed SC scheduler of every annotated region and label. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy} {P : s.CTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

local notation "env" => envEq (𝔸 := 𝔸) h I.base
local notation "ty" => tyEq (𝔸 := 𝔸) h I.base
local notation "exitEq" => labEq (𝔸 := 𝔸) h I.base

variable (hE : I.mach.Equivariant)
include hE

theorem scheduled_tree {X Y : NomCat.{0,0} 𝔸} (e : X = Y) {c : (T₀).Tr X}
    (hc : ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) c) (w : W) :
    ScheduledAt h I hf hl T e c (tree (actionReplies h I hf hl) e c) w := by
  cases e
  obtain ⟨D, hs⟩ := hc
  have r := RAV.PRelab.init (t := Tree.forget c) (hf := actionReplies h I hf hl) ⟨D, Tree.forget_supports hs⟩
  rw [← Tree.forget_relabel] at r
  have H := scheduled (Designated.Ref.Model.mt_equivariant hE) r w
  have O := out_eq (Designated.Ref.Model.mt_equivariant hE) r w
  rw [← threadMachine h I hf hl] at H O
  exact ⟨fun D a v => H.1 (Res.mk D (a, v)), H.2.1, H.2.2.1, H.2.2.2, O⟩

theorem scheduled_reg (r : CTm T₀ Γ ξ L .reg) (γ : (I₀).env Γ) (w : W) :
    ScheduledAt h I hf hl T (exitEq L) (r.den γ) ((term h I hf hl T r).den (elem (env Γ) γ)) w := by
  erw [← den h I hf hl T r γ]
  exact scheduled_tree h I hf hl T hE (exitEq L) ⟨supp γ, r.supports_den γ⟩ w

theorem scheduled_lab {K : s.LTy} (r : CTm T₀ Γ ξ L (.lab K)) (γ : (I₀).env Γ)
    (a : (I₀).lab K) (w : W) :
    ScheduledAt h I hf hl T (exitEq L) (r.den γ a)
      ((term h I hf hl T r).den (elem (env Γ) γ) (elem (exitEq K) a)) w := by
  erw [← den h I hf hl T r γ a]
  exact scheduled_tree h I hf hl T hE (exitEq L) ⟨_, lab_support h I hf hl T r γ a subset_rfl⟩ w

end SSA.SignatureRestriction.Proofs

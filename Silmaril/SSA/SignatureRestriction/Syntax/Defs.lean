module

public import Silmaril.SSA.SignatureRestriction.Model.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.TermNode.Thms

/-! Changing signatures of Krishnaswami’s annotated regions and label terms. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref
open scoped ProdAlg
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy} {P : s.CTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

/-- A ghost binder stays ghost. -/
def mark : {Γ : Ctx s} → Comp Γ → Comp (h.ctx Γ)
  | _, .nil => .nil
  | _, .c ξ => .c (mark ξ)
  | _, .g ξ => .g (mark ξ)

theorem mark_ctx (ξ : Comp Γ) : h.ctx ξ.ctx = (mark h ξ).ctx := by
  induction ξ with
  | nil => rfl
  | c _ ih => exact congrArg (List.cons _) ih
  | g _ ih => exact ih

/-- Rename a computational value without giving it access to a ghost binder. -/
noncomputable def value {A : s.Ty} (v : Tm s .pure ξ.ctx A) : Tm t .pure (mark h ξ).ctx (h.ty A) :=
  mark_ctx h ξ ▸ v.map h

/-- Push a state assertion forward by inverse image along the environment bijection. -/
def assertion (H : Assn (I₀).toInterpretation Γ) : Assn I.toInterpretation (h.ctx Γ) where
  sat γ := H.sat (elem (envEq (𝔸 := 𝔸) h I.base Γ).symm γ)
  smul_mem π γ w hm := by
    rw [elem_smul]
    exact H.smul_mem π _ w hm

def pre (H : CAssn T₀ Γ) : CAssn T (h.ctx Γ) where
  sat γ := H.sat (elem (envEq (𝔸 := 𝔸) h I.base Γ).symm γ)
  smul_mem π γ w hm := by
    rw [elem_smul]
    exact H.smul_mem π _ w hm

/-- Fork and lock formulas retain their levels. -/
def formula (F : FmlIn T₀ Γ) : FmlIn T (h.ctx Γ) where
  «at» γ := F.at (elem (envEq (𝔸 := 𝔸) h I.base Γ).symm γ)
  at_smul π γ := by rw [elem_smul]; exact F.at_smul π _
  lv := F.lv
  lvl_at _ := F.lvl_at _

/-- Accommodate the propositional type equalities of the two operation signatures. -/
def call {Δ : Ctx t} {η : Comp Δ} {l : t.LTy} (k : t.EOp) {A Z : t.Ty}
    (e : t.esrc k = A) (d : t.etrg k = Z)
    (v : Tm t .pure η.ctx A) (r : CTm T (Z :: Δ) η.c l .reg) : CTm T Δ η l .reg :=
  .op k (e.symm ▸ v) (d.symm ▸ r)

/-- Change all opcodes, type indices and annotations of a term. -/
noncomputable def term : {Γ : Ctx s} → {ξ : Comp Γ} → {L : s.LTy} → {P : s.CTy} →
    CTm T₀ Γ ξ L P → CTm T (h.ctx Γ) (mark h ξ) (h.lty L) (h.cty P)
  | _, _, _, _, .stoup => .stoup
  | _, _, _, _, .fst r => .fst (term r)
  | _, _, _, _, .snd r => .snd (term r)
  | _, _, _, _, .pair r u => .pair (term r) (term u)
  | _, _, _, _, .top => .top
  | _, _, _, _, .lam r => .lam (term r)
  | _, _, _, _, .fix r u => .fix (term r) (term u)
  | _, ξ, _, _, .app r v => .app (term r) (value h (ξ := ξ) v)
  | _, ξ, _, _, .let_ v r => .let_ (value h (ξ := ξ) v) (term r)
  | _, ξ, _, _, .op k v r =>
      call h I T (h.eop k) (h.esrc k) (h.etrg k) (value h (ξ := ξ) v) (term r)
  | _, ξ, _, _, .letpair v r => .letpair (value h (ξ := ξ) v) (term r)
  | _, ξ, _, _, .case v r u => .case (value h (ξ := ξ) v) (term r) (term u)
  | _, ξ, _, _, .abort v => .abort (value h (ξ := ξ) v)
  | _, _, _, _, .slet r u => .slet (term r) (term u)
  | _, _, _, _, .observe A H r => .observe (h.ty A) (assertion h I hf hl H) (term r)
  | _, _, _, _, .fork H K c r =>
      .fork (formula h I hf hl T H) (formula h I hf hl T K) (term c) (term r)
  | _, ξ, _, _, .join v r => .join (value h (ξ := ξ) v) (term r)
  | _, ξ, _, _, .detach v r => .detach (value h (ξ := ξ) v) (term r)
  | _, _, _, _, .newlock H r => .newlock (formula h I hf hl T H) (term r)
  | _, ξ, _, _, .acquire v r => .acquire (value h (ξ := ξ) v) (term r)
  | _, ξ, _, _, .release v r => .release (value h (ξ := ξ) v) (term r)
  | _, ξ, _, _, .destroy v r => .destroy (value h (ξ := ξ) v) (term r)

end SSA.SignatureRestriction

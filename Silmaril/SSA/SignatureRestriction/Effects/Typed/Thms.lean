module

public import Silmaril.SSA.SignatureRestriction.SC.Thms
public import Silmaril.SSA.SignatureRestriction.Effects.Safety.Thms

import Silmaril.Proofs.SSA.SignatureRestriction.Effects.Typed

/-! Preservation of the standard SC interpretation of an effect under a signature morphism. -/

public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

local notation "env" => envEq (𝔸 := 𝔸) h I.base
local notation "exitEq" => labEq (𝔸 := 𝔸) h I.base
open Designated.SC
open scoped ProdAlg

local notation "mapR" => term h I hf hl T
local notation "mapL" => label h I hf hl T
local notation "mapP" => pre h I hf hl T
local notation "hb" => actionReplies h I hf hl

/-- The effect promised at a label exit uses the same bit triple. -/
theorem label_fx (R : LTyR (T₀).parts Γ L) (x : (I₀).lab L) :
    (mapL R).fx (elem (exitEq L) x) = R.fx x :=
  Proofs.label_fx h I hf hl T R x

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

local notation "srcEff" => EffSem.std (equivariant h I hf hl hE) (noInvent h I hf hl hI)
  hW (localActions h I hf hl hL)
local notation "dstEff" => EffSem.std hE hI hW hL

/-- Relabel an effect-safe tree at its translated label type. -/
theorem effAt (π : Pred) (R : LTyR (T₀).parts Γ L) (γ : (I₀).env Γ) (D : Finset 𝔸)
    (c : (T₀).Tr ((I₀).lab L)) (q : LPart 𝔸 W T.Fml) (hv : EffAt srcEff π R γ D c q) :
    EffAt dstEff π (mapL R) (elem (env Γ) γ) D (tree hb (exitEq L) c) q :=
  Proofs.effAt h I hf hl T hE hI hW hL π R γ D c q hv

/-- Semantic transport accepts a weaker set of promised predicates in the target. -/
theorem effReg (R : LTyR (T₀).parts Γ L) (r : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ)
    {δ δ' : Fx} (bd : δ.le δ') (hv : CEffReg srcEff R r H δ) :
    CEffReg dstEff (mapL R) (mapR r) (mapP H) δ' :=
  Proofs.effReg h I hf hl T hE hI hW hL R r H bd hv

/-- At every label argument, all predicates promised by the input label survive. -/
theorem effLab {K : s.LTy} (R : LTyR (T₀).parts Γ L) (r : CTm T₀ Γ ξ L (.lab K))
    (H : LTyR (T₀).parts Γ K) (hv : CEffLab srcEff R r H) :
    CEffLab dstEff (mapL R) (mapR r) (mapL H) :=
  Proofs.effLab h I hf hl T hE hI hW hL R r H hv

end SSA.SignatureRestriction

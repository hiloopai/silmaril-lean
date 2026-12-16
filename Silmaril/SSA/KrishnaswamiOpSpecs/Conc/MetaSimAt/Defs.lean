module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaSimAt.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-! ## Assertions with the same states where a property of the environment holds -/

section EqOn

variable {Γ : Ctx S} {ξ : Comp Γ}

namespace CAssn

variable {φ : I.env Γ → Prop} {X Y X' Y' : CAssn T Γ}

theorem eqOn_preAt {f : S.EOp} {sp : OpSpec T f} (a : sp.AnnIn Γ)
    {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn φ (OpSpec.preAt a v e) (OpSpec.preAt a v' e) := fun γ hγ => by
  show sp.pre _ (I.val v γ) _ = sp.pre _ (I.val v' γ) _
  rw [hv γ hγ]

theorem eqOn_postAt {f : S.EOp} {sp : OpSpec T f} (a : sp.AnnIn Γ)
    {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (hv : ∀ γ, φ γ → I.val v γ = I.val v' γ) :
    CAssn.EqOn (fun γ : I.env (S.etrg f :: Γ) => φ γ.1) (OpSpec.postAt a v e)
      (OpSpec.postAt a v' e) := fun γ hγ => by
  show sp.post _ (I.val v γ.1) _ _ = sp.post _ (I.val v' γ.1) _ _
  rw [hv γ.1 hγ]

end CAssn

end EqOn

/-! ## (S5) for a second term -/

variable {𝓔 : CEffAlg T}

/-- What the theorem says of a judgement: a typing of a term gives, for a frame `F` and for a term
related to it where `F` has a state, the typing of that term beside `F`.  Nothing is said of an
equation. -/
def CJudg.SimAtOK (Sg : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ (F : CAssn T Γ) (ξ' : Comp Γ) (r' : CTm T Γ ξ' _ .reg),
      r.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) r' →
      CDerOn Sg 𝓔 Ax R (.reg μ (L.star F) r' (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ (F : CAssn T Γ) (ξ' : Comp Γ) (t' : CTm T Γ ξ' _ (.lab _)),
      t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t' →
      CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t' (M.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.Specified

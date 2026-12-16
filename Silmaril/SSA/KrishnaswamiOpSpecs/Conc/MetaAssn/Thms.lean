module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.OpSpec.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Conc.MetaAssn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaAssn.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S}

variable {T : ThrModel I 𝒩}

namespace OpSpec

variable {f : S.EOp} {sp : OpSpec T f}

@[csubst] theorem preAt_substS (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (σ : Subst Γ Δ) :
    (preAt a v e).substS σ = preAt (a.subst σ) (v.subst σ) (e.subst σ) :=
  proof_preAt_substS a v e σ

@[csubst] theorem postAt_substS (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (σ : Subst Γ Δ) :
    (postAt a v e).substS σ.lift = postAt (a.subst σ) (v.subst σ) (e.subst σ) :=
  proof_postAt_substS a v e σ

@[csubst] theorem takeAt_substS (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (σ : Subst Γ Δ) :
    (takeAt a v e).substS σ.lift = takeAt (a.subst σ) (v.subst σ) (e.subst σ) :=
  proof_takeAt_substS a v e σ

@[csubst] theorem putAt_substS (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (σ : Subst Γ Δ) :
    (putAt a v e).substS σ.lift = putAt (a.subst σ) (v.subst σ) (e.subst σ) :=
  proof_putAt_substS a v e σ

/-- The exchange is kept by a substitution. -/
theorem Exch.substS {a : sp.AnnIn Γ} {v : Tm S .pure Γ (S.esrc f)} {e : Tm S .pure Γ sp.G}
    {F : CAssn T Γ} {F' : CAssn T (S.etrg f :: Γ)} (h : Exch a v e F F') (σ : Subst Γ Δ) :
    Exch (a.subst σ) (v.subst σ) (e.subst σ) (F.substS σ) (F'.substS σ.lift) := by
  have h' := Assn.Entails.substS h σ.lift
  simp only [csubst] at h'
  exact h'

end OpSpec

end Ref

end SSA.Designated

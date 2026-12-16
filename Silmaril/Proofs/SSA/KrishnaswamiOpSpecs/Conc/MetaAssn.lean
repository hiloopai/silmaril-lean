module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.OpSpec.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaAssn.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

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

@[local csubst] theorem proof_preAt_substS (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (σ : Subst Γ Δ) :
    (preAt a v e).substS σ = preAt (a.subst σ) (v.subst σ) (e.subst σ) :=
  Assn.ext fun δ => by
    show sp.pre (a.at (T.parts.substEnv σ δ)) (I.val v (T.parts.substEnv σ δ))
        (I.val e (T.parts.substEnv σ δ)) =
      sp.pre (a.at (I.substEnv σ δ)) (I.val (v.subst σ) δ) (I.val (e.subst σ) δ)
    rw [T.substEnv_eq, I.val_subst, I.val_subst]

@[local csubst] theorem proof_postAt_substS (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (σ : Subst Γ Δ) :
    (postAt a v e).substS σ.lift = postAt (a.subst σ) (v.subst σ) (e.subst σ) :=
  Assn.ext fun δ => by
    show sp.post (a.at (T.parts.substEnv σ.lift δ).1) (I.val v (T.parts.substEnv σ.lift δ).1)
        (I.val e (T.parts.substEnv σ.lift δ).1) (T.parts.substEnv σ.lift δ).2 =
      sp.post (a.at (I.substEnv σ δ.1)) (I.val (v.subst σ) δ.1) (I.val (e.subst σ) δ.1) δ.2
    rw [T.substEnv_eq, I.substEnv_lift', I.val_subst, I.val_subst]

@[local csubst] theorem proof_takeAt_substS (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (σ : Subst Γ Δ) :
    (takeAt a v e).substS σ.lift = takeAt (a.subst σ) (v.subst σ) (e.subst σ) :=
  Assn.ext fun δ => by
    show sp.take (a.at (T.parts.substEnv σ.lift δ).1) (I.val v (T.parts.substEnv σ.lift δ).1)
        (I.val e (T.parts.substEnv σ.lift δ).1) (T.parts.substEnv σ.lift δ).2 =
      sp.take (a.at (I.substEnv σ δ.1)) (I.val (v.subst σ) δ.1) (I.val (e.subst σ) δ.1) δ.2
    rw [T.substEnv_eq, I.substEnv_lift', I.val_subst, I.val_subst]

@[local csubst] theorem proof_putAt_substS (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (σ : Subst Γ Δ) :
    (putAt a v e).substS σ.lift = putAt (a.subst σ) (v.subst σ) (e.subst σ) :=
  Assn.ext fun δ => by
    show sp.put (a.at (T.parts.substEnv σ.lift δ).1) (I.val v (T.parts.substEnv σ.lift δ).1)
        (I.val e (T.parts.substEnv σ.lift δ).1) (T.parts.substEnv σ.lift δ).2 =
      sp.put (a.at (I.substEnv σ δ.1)) (I.val (v.subst σ) δ.1) (I.val (e.subst σ) δ.1) δ.2
    rw [T.substEnv_eq, I.substEnv_lift', I.val_subst, I.val_subst]

end OpSpec

end Ref

end SSA.Designated

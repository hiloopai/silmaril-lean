module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryDiv.Thread.PoolTotClDiv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiHereditaryDiv.Conc.TotClRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/TotClRo.lean
   Revision 0a48f25ba051d6a242a71b95bc0ab562d7694c2e. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F F' : CAssn T Γ}

/-- Hereditary read-only strengthening from the two alternatives on runs.
Require fitting starts on `P` and lockset-insensitive exits in `L`. Both
the invariant and the separating frame may inspect the lockset. -/
theorem _root_.SSA.Ref.scTotCl_roInv (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a) (hL : ∀ γ e, SSA.NoLockset (L.at γ e))
    (hst : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (hv : (scTotCl T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      (∃ x : I.lab l, Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1) ∨
      Pool.LeRet I.Mt T.sem D (r.den γ) ⊥ q.1)
    (φ : Fx) : (scTotCl T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scTotCl_roInv hE hI hW1 hLoc hL hst hv hro φ

/-- The same semantic inference from the read-only component of the
region effect on runs. The conclusion is hereditary region validity. -/
theorem _root_.SSA.Ref.scTotCl_roInvAtR (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a) {δ : Fx}
    (hL : ∀ γ e, SSA.NoLockset (L.at γ e))
    (hst : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (hv : (scTotCl T).ValidReg L r P) (he : V4b3f8f5b.SC.CEffRegR L r P δ) (hro : δ.ro) (φ : Fx) :
    (scTotCl T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scTotCl_roInvAtR hE hI hW1 hLoc hL hst hv he hro φ

end Designated.Ref

end SSA

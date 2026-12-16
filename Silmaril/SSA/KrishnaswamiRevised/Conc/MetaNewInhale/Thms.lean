module

public import Silmaril.SSA.Krishnaswami.Conc.MetaNewInhale.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaComm.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaNewInhale

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaNewInhale.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem SubDRev.preLe : {l : S.LTy} → {L M : LTyR I Γ l} → SubDRev L M → L.PreLe M :=
  @SubDRev.proof_preLe 𝔸 _ _ S W _ I Γ

section Laws

variable {R : CRuleRev → Prop} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem GenLabRev.stoup_aux {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLabRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t M) : StoupPre L t M :=
  GenLabRev.proof_stoup_aux h

variable (hS : ∀ c, c.isGen = true → R c)

include hS

/-- At the stoup `(n : Loc) ⇒ (n # Γ) ! φ`, the region `new n. k n` is typed at every
precondition. -/
theorem CDerOnRev.new_jump_fresh (hn : R .new) (ha : R .app) (hst : R .stoup) (P : CAssn T Γ)
    {φ : Fx} {ε : 𝓔.E Γ} (hφ : φ.le (𝓔.fx (𝓔.wk (A := .base I.loc) ε))) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ (.arr (.base I.loc) Assn.fresh φ)
      (.new (.app .stoup (.var .z))) P (𝓔.seq 𝓔.new ε)) :=
  CDerOnRev.proof_new_jump_fresh hS hn ha hst P hφ

variable (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hI hE hE'

/-- At the stoup `(n : Loc) ⇒ (n # Γ) ! φ`, the region `inhale n : Loc. emp; k n` is not typed at
`⊤`, if some location has a name of some environment. -/
theorem CDerOnRev.not_inhale_jump_fresh {φ : Fx} {ε : 𝓔.E Γ}
    (hx : ∃ (γ : T.parts.env Γ) (a : T.parts.ty (.base I.loc)),
      ¬ Disjoint (supp (𝔸 := 𝔸) a) (supp γ)) :
    ¬ CDerOnRev Sg 𝓔 Ax R (.reg μ (.arr (.base I.loc) Assn.fresh φ)
      (.inhale (.base I.loc) Assn.emp (.app .stoup (.var .z))) Assn.top ε) :=
  CDerOnRev.proof_not_inhale_jump_fresh hS hI hE hE' hx

end Laws

end Ref

end SSA

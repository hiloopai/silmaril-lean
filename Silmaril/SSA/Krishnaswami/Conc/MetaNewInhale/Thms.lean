module

public import Silmaril.SSA.Krishnaswami.Conc.MetaNewInhale.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaNewInhale

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaNewInhale.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem LTyR.PreLe.meet : {l : S.LTy} → {L M₁ M₂ : LTyR I Γ l} → L.PreLe M₁ → L.PreLe M₂ →
    L.PreLe (M₁.meet M₂) :=
  @LTyR.PreLe.proof_meet 𝔸 _ _ S W _ I Γ

theorem LTyR.PreLe.ex {A : S.Ty} : {l : S.LTy} → {L : LTyR I Γ l} → {M : LTyR I (A :: Γ) l} →
    (L.wk (A := A)).PreLe M → L.PreLe M.ex :=
  @LTyR.PreLe.proof_ex 𝔸 _ _ S W _ I Γ A

section Laws

variable {R : CRule → Prop} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem GenLab.stoup_aux {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : GenLab Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t M) : StoupPre L t M :=
  GenLab.proof_stoup_aux h

variable (hS : ∀ c, c.isGen = true → R c)

include hS

/-- At the stoup `(n : Loc) ⇒ (n # Γ) ! φ`, the region `new n. k n` is typed at every
precondition. -/
theorem CDerOn.new_jump_fresh (hn : R .new) (ha : R .app) (hst : R .stoup) (P : CAssn T Γ)
    {φ : Fx} {ε : 𝓔.E Γ} (hφ : φ.le (𝓔.fx (𝓔.wk (A := .base I.loc) ε))) :
    CDerOn Sg 𝓔 Ax R (.reg μ (.arr (.base I.loc) Assn.fresh φ)
      (.new (.app .stoup (.var .z))) P (𝓔.seq 𝓔.new ε)) :=
  CDerOn.proof_new_jump_fresh hS hn ha hst P hφ

variable (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hI hE hE'

/-- At the stoup `(n : Loc) ⇒ (n # Γ) ! φ`, the region `inhale n : Loc. emp; k n` is not typed at
`⊤`, if some location has a name of some environment. -/
theorem CDerOn.not_inhale_jump_fresh {φ : Fx} {ε : 𝓔.E Γ}
    (hx : ∃ (γ : T.parts.env Γ) (a : T.parts.ty (.base I.loc)),
      ¬ Disjoint (supp (𝔸 := 𝔸) a) (supp γ)) :
    ¬ CDerOn Sg 𝓔 Ax R (.reg μ (.arr (.base I.loc) Assn.fresh φ)
      (.inhale (.base I.loc) Assn.emp (.app .stoup (.var .z))) Assn.top ε) :=
  CDerOn.proof_not_inhale_jump_fresh hS hI hE hE' hx

end Laws

end Ref

end SSA

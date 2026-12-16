module

public import Silmaril.SSA.Refinement.UniformDer.Local.Defs
import Silmaril.Proofs.SSA.Refinement.UniformDer.Variant

/-!
# Well-founded feedback from the square alone

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) {E : EqSem T}
  (hw : NomSepAlg.W1 A W)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

include he hw

/-- The projected loop solves the source unfolding equation. No purity premise
or special field of the equality is needed. -/
theorem unfolding (hs : CValidLab L s K) (ht' : CValidLab (.prod K M') t' M')
    (eq : Square E K M M' t t' h) :
    CEqLab E L (h.ssubst (.fix s t')) (t.ssubst (.pair s (h.ssubst (.fix s t')))) M :=
  Proofs.unfolding he hw hs ht' eq

/-- A decreasing source variant suffices for every designated SC equality.
The body needs only partial validity at the smaller-variant postcondition. -/
theorem feedback_variant {O : S.Ty} {V : LTyR T.parts (O :: Γ) m}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm A) a b, ρ a b → ρ (π • a) (π • b)) (wf : WellFounded ρ)
    (hs : CValidLab L s K) (ht : CValidLab (.prod K.wk (V.lower ρ hρ)) t.wkG V)
    (ht' : CValidLab (.prod K M') t' M') (eq : Square E K V.ex M' t t' h) :
    CEqLab E L (.fix s t) (h.ssubst (.fix s t')) V.ex :=
  (CEqLab.fixUnique he hw ρ hρ wf hs ht (unfolding he hw hs ht' eq)).symm

end SSA.Designated.Ref.UniformDer

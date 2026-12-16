module

public import Silmaril.SSA.Refinement.UniformDer.Local.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SameTree.Thms

/-!
# Transporting a solution of the unfolding equation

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

namespace Proofs

theorem unfolding (hs : CValidLab L s K) (ht' : CValidLab (.prod K M') t' M')
    (eq : Square E K M M' t t' h) :
    CEqLab E L (h.ssubst (.fix s t')) (t.ssubst (.pair s (h.ssubst (.fix s t')))) M := by
  have r : CEqLab E L s s K := CEqLab.refl he hw hs
  have rr := CEqLab.slet (r.pair (r.fix (CEqLab.refl he hw ht'))) eq
  intro γ x q hq D hD hp
  have e := rr.symm γ x q hq D hD hp
  let ret : CTm T Γ ξ l (.lab (.prod k m')) := .pair s (.fix s t')
  let proj : CTm T Γ ξ (.prod k m') (.lab (.prod k m)) := .pair (.fst .stoup) (h.ssubst (.snd .stoup))
  change RelAt E L γ D (Tree.bind ((h.ssubst t').den γ x) (ret.den γ))
    (Tree.bind ((t.ssubst proj).den γ x) (ret.den γ)) q at e
  have endR (y : I.lab m') : Tree.bind (t'.den γ y) (ret.den γ) = (CTm.fix s t').den γ y := by
    rw [CTm.den_fix_beta, CTm.den_ssubst_lab]
  have endL (y : I.lab (.prod k m)) : Tree.bind (proj.den γ y) (ret.den γ) =
      (CTm.pair s (h.ssubst (.fix s t'))).den γ y := by
    cases y with
    | inl z => exact Tree.ret_bind _ _
    | inr z =>
      change Tree.bind ((h.ssubst (.snd .stoup)).den γ z) (ret.den γ) =
        (h.ssubst (.fix s t')).den γ z
      rw [CTm.den_ssubst_lab, Tree.bind_assoc, CTm.den_ssubst_lab]
      congr 1
      funext v
      exact Tree.ret_bind _ _
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, Tree.bind_assoc, Tree.bind_assoc] at e
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  simpa only [endL, endR] using e

end Proofs

end SSA.Designated.Ref.UniformDer

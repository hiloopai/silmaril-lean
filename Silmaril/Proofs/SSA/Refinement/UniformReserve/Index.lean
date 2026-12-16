module

public import Silmaril.SSA.Refinement.UniformReserve.Index.Defs

/-!
# Keep the ghost index through feedback and hide it at the outer equation

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformReserve

open _root_.SSA.Ref
open Nom SepAlg UniformDer
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

namespace Proofs

theorem derive {O : S.Ty} {V : LTyR T.parts (O :: Γ) m}
    (laws : CAx.SubstClosed Ax) (idx : Indexed M h V) (pure : h.Pure)
    (exit : CDerOn Sg 𝓔 Ax Rules (.lab .part L s K))
    (step : CDerOn Sg 𝓔 Ax Rules (.lab .part (.prod K.wk V) t.wkG V))
    (other : CDerOn Sg 𝓔 Ax Rules (.lab .part (.prod K M') t' M'))
    (map : CDerOn Sg 𝓔 Ax Rules (.lab .part M' h M))
    (square : CDerOn Sg 𝓔 Ax Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    CDerOn Sg 𝓔 Ax Rules (.eqLab true L (.fix s t) (h.ssubst (.fix s t')) M) := by
  have wk {j : CJudg T 𝓔} (d : CDerOn Sg 𝓔 Ax Rules j) : CDerOn Sg 𝓔 Ax Rules (j.wkG O) :=
    d.wkG (.inr rfl) (fun _ _ => .inl (by decide)) (fun _ _ => CLaw.substClosed laws) O
  have sq := CDerOn.eqSubLab (.inl (by decide)) (wk square) idx.within
  have hh := CDerOn.subLab (.inr rfl) .part (wk map) idx.within
  refine CDerOn.eqSubLab (.inl (by decide)) (.eqExLab (.inl (by decide)) ?_) idx.cover
  rw [CTm.ssubst_wkG]
  refine CDerOn.fixUnifN (.inl (by decide)) (pure.ren MRen.wkG) idx.keeps (wk exit) step (wk other) hh ?_
  rw [CTm.ssubst_wkG, CTm.ssubst_wkG] at sq
  have proj : (CTm.pair (.fst .stoup) (h.ssubst (.snd .stoup)) :
      CTm T Γ ξ (.prod k m') (.lab (.prod k m))).wkG (A := O) =
      CTm.pair (.fst .stoup) (h.wkG.ssubst (.snd .stoup)) := by
    erw [← CTm.ssubst_wkG h (CTm.snd .stoup : CTm T Γ ξ (.prod k m') (.lab m'))]
    rfl
  rw [proj] at sq
  exact sq

end Proofs

end SSA.Designated.Ref.UniformReserve

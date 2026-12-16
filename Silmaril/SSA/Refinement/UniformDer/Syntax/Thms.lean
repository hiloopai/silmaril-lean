module

public import Silmaril.SSA.Refinement.UniformDer.Syntax.Defs
import Silmaril.Proofs.SSA.Refinement.UniformDer.Syntax

/-!
# Deriving uniformity by uniqueness in the original calculus

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref
open Nom SepAlg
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

/-- Composition of stoup substitutions, including under thread and ghost binders. -/
theorem associate {P : S.CTy} (a : CTm T Γ ξ m P)
    (b : CTm T Γ ξ k (.lab m)) (c : CTm T Γ ξ l (.lab k)) :
    (a.ssubst b).ssubst c = a.ssubst (b.ssubst c) :=
  Proofs.associate a b c

/-- A derivation of the square gives a derivation of the unfolding using no
unrestricted outer uniformity. Stoup substitution uses S4 without `roInv`. -/
theorem derive_unfolding (laws : CAx.SubstClosed Ax)
    (hs : CDerOn Sg 𝓔 Ax Rules (.lab .part L s K))
    (ht : CDerOn Sg 𝓔 Ax BodyRules (.lab .part (.prod K M) t M))
    (ht' : CDerOn Sg 𝓔 Ax BodyRules (.lab .part (.prod K M') t' M'))
    (hh : CDerOn Sg 𝓔 Ax BodyRules (.lab .part M' h M))
    (eq : CDerOn Sg 𝓔 Ax Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    CDerOn Sg 𝓔 Ax Rules (.eqLab true L (h.ssubst (.fix s t'))
      (t.ssubst (.pair s (h.ssubst (.fix s t')))) M) :=
  Proofs.derive_unfolding laws hs ht ht' hh eq

/-- Eliminate this outer uniformity step from the original derivation system.
The source has a variant. The map need not even be pure. -/
theorem derive_feedback {O : S.Ty} {V : LTyR T.parts (O :: Γ) m}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm A) a b, ρ a b → ρ (π • a) (π • b)) (wf : WellFounded ρ)
    (laws : CAx.SubstClosed Ax)
    (hs : CDerOn Sg 𝓔 Ax Rules (.lab .part L s K))
    (ht : CDerOn Sg 𝓔 Ax BodyRules (.lab .part (.prod K V.ex) t V.ex))
    (ht' : CDerOn Sg 𝓔 Ax BodyRules (.lab .part (.prod K M') t' M'))
    (hh : CDerOn Sg 𝓔 Ax BodyRules (.lab .part M' h V.ex))
    (dec : CDerOn Sg 𝓔 Ax Rules (.lab .part (.prod K.wk (V.lower ρ hρ)) t.wkG V))
    (eq : CDerOn Sg 𝓔 Ax Rules (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') V.ex)) :
    CDerOn Sg 𝓔 Ax Rules (.eqLab true L (.fix s t) (h.ssubst (.fix s t')) V.ex) :=
  .symmLab (.inl (by decide)) (.fixUnique (.inl (by decide)) ρ hρ wf hs dec
    (derive_unfolding laws hs ht ht' hh eq))

end SSA.Designated.Ref.UniformDer

module

public import Silmaril.SSA.AnnotatedTransport.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Hom.Thms

/-!
# Renaming annotated thread terms

New Silmaril construction for Neel Krishnaswami's `ssa-v2`, concurrent
`model.md` §5.14 and `theorems.md` §6.6 (X1).
-/

@[expose] public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open scoped ProdAlg

variable {S U : Sig} (h : S.Hom U)

/-- Preserve the computational and ghost marking of each variable. -/
@[reducible]
def marks : {Γ : Ctx S} → Comp Γ → Comp (h.ctx Γ)
  | _, .nil => .nil
  | _, .c ξ => (marks ξ).c
  | _, .g ξ => (marks ξ).g

theorem marks_ctx {Γ : Ctx S} (ξ : Comp Γ) : h.ctx ξ.ctx = (marks h ξ).ctx := by
  induction ξ with
  | nil => rfl
  | c m ih => exact congrArg (List.cons _) ih
  | g m ih => exact ih

/-- Renaming of a computational value, using the source map on pure terms. -/
noncomputable def value {Γ : Ctx S} {X : S.Ty} (ξ : Comp Γ) (v : Tm S .pure ξ.ctx X) :
    Tm U .pure (marks h ξ).ctx (h.ty X) :=
  marks_ctx h ξ ▸ v.map h

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {J : Interpretation A B' W}
  {T : ThrModel I N} {V : ThrModel J (h.thr N)}

/-- The three kinds of annotations that are not erased syntax. -/
structure Annotations (T : ThrModel I N) (V : ThrModel J (h.thr N)) where
  plain : ∀ {Γ : Ctx S}, Assn I Γ → Assn J (h.ctx Γ)
  assn : ∀ {Γ : Ctx S}, CAssn T Γ → CAssn V (h.ctx Γ)
  formula : ∀ {Γ : Ctx S}, FmlIn T Γ → FmlIn V (h.ctx Γ)

variable {h}

/-- Change just the result type bound by the operation. -/
def castBody {Γ : Ctx S} {ξ : Comp Γ} {X Y : S.Ty} {l : S.LTy}
    (eq : X = Y) (r : CTm T (X :: Γ) ξ.c l .reg) : CTm T (Y :: Γ) ξ.c l .reg :=
  eq ▸ r

def castPost {Γ : Ctx S} {X Y : S.Ty} (eq : X = Y) (P : CAssn T (X :: Γ)) :
    CAssn T (Y :: Γ) := eq ▸ P

namespace Annotations

variable (a : Annotations h T V)

/-- Keep the effect summaries recorded at arrows. -/
def label {Γ : Ctx S} : {l : S.LTy} → LTyR T.parts Γ l → LTyR V.parts (h.ctx Γ) (h.lty l)
  | _, .arr X P φ => .arr (h.ty X) (a.assn P) φ
  | _, .prod L M => .prod (label L) (label M)
  | _, .top => .top

/-- Rename every constructor, including the annotations erased by the
computational term map. The name designations are `h.thr N`. -/
noncomputable def term : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {k : S.CTy} →
    CTm T Γ ξ l k → CTm V (h.ctx Γ) (marks h ξ) (h.lty l) (h.cty k)
  | _, _, _, _, .stoup => .stoup
  | _, _, _, _, .fst t => .fst (term t)
  | _, _, _, _, .snd t => .snd (term t)
  | _, _, _, _, .top => .top
  | _, _, _, _, .pair t s => .pair (term t) (term s)
  | _, _, _, _, .lam r => .lam (term r)
  | _, _, _, _, .fix s t => .fix (term s) (term t)
  | _, _, _, _, .slet t r => .slet (term t) (term r)
  | _, ξ, _, _, .app t v => .app (term t) (value h ξ v)
  | _, ξ, _, _, .let_ v r => .let_ (value h ξ v) (term r)
  | _, ξ, _, _, .op f v r =>
    .op (h.eop f) (Tm.castTy (h.esrc f).symm (value h ξ v))
      (castBody (h.etrg f).symm (term r))
  | _, ξ, _, _, .letpair v r => .letpair (value h ξ v) (term r)
  | _, ξ, _, _, .case v r s => .case (value h ξ v) (term r) (term s)
  | _, ξ, _, _, .abort v => .abort (value h ξ v)
  | _, _, _, _, .observe X P r => .observe (h.ty X) (a.plain P) (term r)
  | _, _, _, _, .fork P Q c r => .fork (a.formula P) (a.formula Q) (term c) (term r)
  | _, ξ, _, _, .join v r => .join (value h ξ v) (term r)
  | _, ξ, _, _, .detach v r => .detach (value h ξ v) (term r)
  | _, _, _, _, .newlock P r => .newlock (a.formula P) (term r)
  | _, ξ, _, _, .acquire v r => .acquire (value h ξ v) (term r)
  | _, ξ, _, _, .release v r => .release (value h ξ v) (term r)
  | _, ξ, _, _, .destroy v r => .destroy (value h ξ v) (term r)

/-- Image of a judgment. Only the grade of a region typing uses the grade map. -/
noncomputable def image {E : CEffAlg T} {H : CEffAlg V} (u : ∀ {Γ : Ctx S}, E.E Γ → H.E (h.ctx Γ)) :
    CJudg T E → CJudg V H
  | .reg μ L r P ε => .reg μ (a.label L) (a.term r) (a.assn P) (u ε)
  | .lab μ L t M => .lab μ (a.label L) (a.term t) (a.label M)
  | .eqReg b L r s P => .eqReg b (a.label L) (a.term r) (a.term s) (a.assn P)
  | .eqLab b L t s M => .eqLab b (a.label L) (a.term t) (a.term s) (a.label M)

end Annotations

end SSA.SignatureTransport

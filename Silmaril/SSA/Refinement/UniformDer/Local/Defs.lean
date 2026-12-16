module

public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolUnifEq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqSound.Thms

/-!
# The outer square and the admissible parts

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- Each admitted base state is also admitted without thread or lock
tokens. The witness may choose another obligation. -/
def AdmitsEmpty (M : LTyR T.parts Γ m) : Prop :=
  ∀ γ x, ∀ q ∈ M.at γ x, ∃ o, ((q.1.1, emp), o) ∈ M.at γ x

/-- The two projected rounds in Krishnaswami's `fixUnif` premise. -/
def Square (E : EqSem T) (K : LTyR T.parts Γ k) (M : LTyR T.parts Γ m)
    (M' : LTyR T.parts Γ m') (t : CTm T Γ ξ (.prod k m) (.lab m))
    (t' : CTm T Γ ξ (.prod k m') (.lab m')) (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  CEqLab E (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M

end SSA.Designated.Ref.UniformDer

module

public import Silmaril.SSA.Refinement.UniformSwap.RankSeparation.Thms
public import Silmaril.SSA.Refinement.UniformSwap.MarkedCuts.Defs

/-!
# Well-founded tests on one typed square

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- Require the observer test only at the two sides of the projected
single-round premise. Independent of the common exit. -/
def BodyRank (M : LTyR T.parts Γ m) (t : CTm T Γ ξ (.prod k m) (.lab m))
    (t' : CTm T Γ ξ (.prod k m') (.lab m')) (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  ∀ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
    (∀ x, h.den γ x = Tree.ret (τ x)) →
      Pool.UniformSwap.RoundRank I.Mt T.sem (Machine.namesPost (postD M γ o)) (supp γ) (t.den γ) (t'.den γ) τ

/-- One common named observer separates the projected single bodies
above all finite mark counts. Neither admits infinitely many marks. -/
def BodyGap (M : LTyR T.parts Γ m) (t : CTm T Γ ξ (.prod k m) (.lab m))
    (t' : CTm T Γ ξ (.prod k m') (.lab m')) (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  ∃ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
    (∀ x, h.den γ x = Tree.ret (τ x)) ∧
      Pool.UniformSwap.RoundGap I.Mt T.sem (Machine.namesPost (postD M γ o)) (supp γ) (t.den γ) (t'.den γ) τ

end SSA.Designated.Ref.UniformSwap

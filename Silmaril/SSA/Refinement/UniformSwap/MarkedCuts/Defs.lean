module

public import Silmaril.SSA.Refinement.UniformSwap.Checkpoint.Thms
public import Silmaril.SSA.Refinement.RunUniformity.Typed.Thms

/-!
# A source condition on typed feedback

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

/-- At each parameter and obligation, test arbitrarily long batches
of the source body. Independent of the common exit and compared body. -/
def MarkedCuts (M : LTyR T.parts Γ m) (t : CTm T Γ ξ (.prod k m) (.lab m))
    (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  ∀ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
    (∀ x, h.den γ x = Tree.ret (τ x)) →
      Pool.UniformSwap.Checkpoints I.Mt T.sem (postD M γ o) (supp γ) (t.den γ) τ

end SSA.Designated.Ref.UniformSwap

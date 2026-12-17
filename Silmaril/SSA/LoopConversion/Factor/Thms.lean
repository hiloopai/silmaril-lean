module

public import Silmaril.SSA.LoopConversion.Factor.Defs

import Silmaril.Proofs.SSA.LoopConversion.Factor

/-!
# Effectful loop simulation by factorization

New sufficient conditions for Neel Krishnaswami's case (c).
Apply to any designated SC equality, including `PoolOrders.SC.EqSem.pool`.
-/

public section
universe u
namespace SSA.LoopConversion
open Machine

section Trees

variable {S : ActSig.{u}} {X Y Z : Type u}

/-- Moving a prefix to the backedge is an identity of entire trees,
including infinite trees and silent divergence. -/
theorem slide (m : X → Tree S.R Z) (b : Z → Tree S.R (Y ⊕ X)) (x : X) :
    Tree.dagger (fun a => Tree.bind (m a) b) x =
      Tree.bind (m x) (Tree.dagger fun z => Tree.bind (b z) (hat m)) :=
  Proofs.slide m b x

end Trees

namespace Labels
open Nom SepAlg Designated.SC Designated.Ref
open scoped ProdAlg
variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable {E : EqSem T} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  {b : CTm T Γ ξ (.prod k m) (.lab m')} {p : CTm T Γ ξ m (.lab m')}

/-- The tree identity for designated labels, with an arbitrary common exit. -/
theorem slide_den (γ : I.env Γ) :
    (CTm.fix e (h.ssubst b)).den γ = (h.ssubst (.fix e (b.ssubst (edge h)))).den γ :=
  Proofs.Labels.slide_den γ

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
include he hw

/-- Both rounds factor through the same intermediate label, executing
the conversion on opposite sides. No variant or restriction on thread formers. -/
theorem factored (ve : CValidLab L e K) (vh : CValidLab J' h J)
    (fst : CEqLab E (.prod K J) t (h.ssubst b) J)
    (snd : CEqLab E (.prod K J') (b.ssubst (edge h)) u J') :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.Labels.factored he hw ve vh fst snd

/-- The original square suffices when the representation change has a
two-sided inverse at the two entry types. Both maps may change the owned heap. -/
theorem reversible (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
    (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J) (vp : CValidLab J p J')
    (old : CEqLab E J (h.ssubst p) .stoup J) (new : CEqLab E J' (p.ssubst h) .stoup J')
    (sq : UniformDer.Square E K J J' t u h) :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.Labels.reversible he hw ve vt vu vh vp old new sq

/-- Transform any valid body by undoing the conversion on entry and
redoing it on feedback. Only the original round trip is required. -/
theorem wrap (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
    (vh : CValidLab J' h J) (vp : CValidLab J p J')
    (old : CEqLab E J (h.ssubst p) .stoup J) :
    CEqLab E L (.fix e t) (h.ssubst (.fix e ((p.ssubst t).ssubst (edge h)))) J :=
  Proofs.Labels.wrap he hw ve vt vh vp old

end Labels
end SSA.LoopConversion

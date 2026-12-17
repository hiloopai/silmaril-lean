module

public import Silmaril.SSA.LoopConversion.Factor.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms

import Silmaril.Proofs.SSA.LoopConversion.Backup

/-! A sufficient condition for Neel Krishnaswami’s simulation of threaded loops. -/

public section
namespace SSA.LoopConversion.Labels
open Nom Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' z : S.LTy}

variable {E : EqSem T} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'} {Z : LTyR T.parts Γ z}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  {a : CTm T Γ ξ z (.lab m)} {r : CTm T Γ ξ m (.lab z)} {π : CTm T Γ ξ m' (.lab z)}

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
include he hw

/-- The conversion `h` can lose information. Save it in the auxiliary entry
by `a` and restore it by `r`. Check that `a ; r` is identity and `r ; h` is
a pure, name-preserving projection from the auxiliary type. The one-round
square for the original `h` now suffices even for threaded, divergent bodies.
No second round trip at the auxiliary type is required. -/
theorem with_backup (unif : E.UnifN)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
    (vh : CValidLab J' h J) (va : CValidLab Z a J) (vr : CValidLab J r Z)
    (undo : CEqLab E J (a.ssubst r) .stoup J) (forget : CEqLab E J' (r.ssubst h) π Z)
    (pure : π.Pure) (names : π.KeepsNames Z)
    (sq : UniformDer.Square E K J J' t u h) :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.with_backup he hw unif ve vt vu vh va vr undo forget pure names sq

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (va : CValidLab Z a J) (vr : CValidLab J r Z)
  (undo : CEqLab E J (a.ssubst r) .stoup J) (forget : CEqLab E J' (r.ssubst h) π Z)

include vt vu vh va vr undo forget in
/-- The auxiliary body satisfies the projected square. No purity is needed. -/
theorem backup_square (sq : UniformDer.Square E K J J' t u h) :
    UniformDer.Square E K Z J' ((r.ssubst t).ssubst (edge a)) u π :=
  Proofs.backup_square he hw vt vu vh va vr undo forget sq

include ve vt vu vh va vr undo forget in
/-- The original equation holds exactly when the auxiliary equation holds.
Neither a round comparison, a second round trip nor purity is required. -/
theorem backup_iff :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J ↔
      CEqLab E L (.fix e ((r.ssubst t).ssubst (edge a))) (π.ssubst (.fix e u)) Z :=
  Proofs.backup_iff he hw ve vt vu vh va vr undo forget

end SSA.LoopConversion.Labels

module

public import Silmaril.SSA.Refinement.UniformReserve.Image.Defs
import Silmaril.Proofs.SSA.Refinement.UniformReserve.Image

/-!
# Uniformity through an intermediate body

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- Recover equality on the target from equality after precomposition.
Temporarily name the missing preimage and forget it at both targets. -/
theorem cancel {E : EqSem (thr A)} {u v : CTm (thr A) Γ ξ l (.lab m')}
    (onto : Onto h M M') (eq : CEqLab E L (h.ssubst u) (h.ssubst v) M) :
    CEqLab E L u v M' :=
  Proofs.cancel onto eq

/-- An inner square to an intermediate target body and the actual outer
square to the desired target suffice when the map covers its invariant.
No bound on hidden names or variant is required. -/
theorem feedback_via {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}
    (onto : Onto h M M') (pure : h.Pure) (exit : Fixed A (.lab .part L s K))
    (step : Fixed A (.lab .part (.prod K M) t M)) (mid : Fixed A (.lab .part (.prod K M') u M'))
    (map : Fixed A (.lab .part M' h M))
    (inner : Fixed A (.eqLab false (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst u) M))
    (outer : Fixed A (.eqLab true (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Proofs.feedback_via onto pure exit step mid map inner outer

end SSA.Designated.SC.Std.UniformReserve

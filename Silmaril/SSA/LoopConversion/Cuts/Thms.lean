module

public import Silmaril.SSA.LoopConversion.Cuts.Defs

import Silmaril.Proofs.SSA.LoopConversion.Cuts

/-! Directional simulation for all finite observations of threaded feedback. -/

public section
namespace SSA.LoopConversion.Labels
open Nom SepAlg Pool Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  {d : CTm T Γ ξ l (.lab m)} {f : CTm T Γ ξ l (.lab m')}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)

include he hi hw hl

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
  (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J)
include ve vt vu vh

/-- Move a prefix conversion through any finite number of rounds.
Only the indicated direction of each order is needed. -/
theorem unroll_forward (sq : Ordered J (h.ssubst u) (t.ssubst (edge h)))
    (vf : CValidLab L f J') (base : Ordered J (h.ssubst f) d) (n : ℕ) :
    Ordered J (h.ssubst (unfoldN e u f n)) (unfoldN e t d n) :=
  Proofs.unroll_forward he hi hw hl ve vt vu vh sq vf base n

/-- Move a backedge conversion to the front in any finite unrolling. -/
theorem unroll_backward (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u))
    (vf : CValidLab L f J') (base : Ordered J d (h.ssubst f)) (n : ℕ) :
    Ordered J (unfoldN e t d n) (h.ssubst (unfoldN e u f n)) :=
  Proofs.unroll_backward he hi hw hl ve vt vu vh sq vf base n

/-- Converted to original for all finite observations. Both the round
order and silence are one-way. The bodies may use threads. -/
theorem finite_forward (sq : Ordered J (h.ssubst u) (t.ssubst (edge h)))
    (quiet : SilentAt l J h) :
    FiniteAt J (h.ssubst (.fix e u)) (.fix e t) :=
  Proofs.finite_forward he hi hw hl ve vt vu vh sq quiet

/-- Original to converted for all finite observations. Even a
partially valid, nonsilent conversion suffices with this round order. -/
theorem finite_backward (sq : Ordered J (t.ssubst (edge h)) (h.ssubst u)) :
    FiniteAt J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.finite_backward he hi hw hl ve vt vu vh sq

/-- With the full square and one-way silence, exactly the two infinite
tests in both directions remain. No effects or locality of labels are required. -/
theorem feedback_iff_infinite
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)
    (quiet : SilentAt l J h) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J ↔
      InfiniteAt J (.fix e t) (h.ssubst (.fix e u)) ∧ InfiniteAt J (h.ssubst (.fix e u)) (.fix e t) :=
  Proofs.feedback_iff_infinite he hi hw hl ve vt vu vh sq quiet

omit ve vt vu vh
/-- A private, totally valid label passes the one-way silence test at
any output type. Its input type need not admit the empty token part. -/
theorem silent_of_private (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (pr : Private h) (v : CValidLabT J' h J) :
    SilentAt l J h :=
  Proofs.silent_of_private he hi hw hl h0 pr v

end SSA.LoopConversion.Labels

module
public import Silmaril.SSA.BasePreservation.InlineModel.Thms
public import Silmaril.SSA.RuleCorrespondence.Labels
import Silmaril.Proofs.SSA.RecordObstruction.Inline.Hiding

/-! # Record equations in the interpretation that refutes weakening

Independent results for Neel Krishnaswami's *ssa-v2*, base theory §1.9.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/current.md`.
-/

public section

namespace SSA.RecordObstruction.Inline
open Ref SSA.Std BasePreservation BasePreservation.InlineModel Escape
variable {N : Type} [DecidableEq N] [Infinite N]
  {Γ : Ctx sig} {A : sig.Ty} {l k : sig.LTy} {L : LTyR (model N) Γ l}
  {K M : LTyR (model N) Γ k} {B : LTyR (model N) (A :: Γ) k}
  {t u : RTm (model N) Γ l (.lab k)}

/-- At a meet, the extra interpretation checks both families of entries. -/
theorem meet_iff :
    Interpreted (.eqLab L t u (K.meet M)) ↔
      Interpreted (.eqLab L t u K) ∧ Interpreted (.eqLab L t u M) := by
  simp only [Interpreted, LTyR.meet_star, RuleCorrespondence.label_meet_iff, forall_and]

/-- A hidden entry checks exactly the tests whose three key expressions come
from the outer context. This allows witnesses of any sort. -/
theorem hide_iff :
    Interpreted (.eqLab L t u B.ex) ↔ ∀ a : Keys Γ,
      EqLab (L.wk.star (a.wk.cells none)) (instrument a.wk t.wk)
        (instrument a.wk u.wk) (B.star (a.wk.cells none)) :=
  Proofs.hide_iff

/-- The interpretation cannot refute a meet of two derivable equations. -/
theorem meet (h : Proven (.eqLab L t u K)) (g : Proven (.eqLab L t u M)) :
    Interpreted (.eqLab L t u (K.meet M)) :=
  meet_iff.mpr ⟨InlineModel.sound h, InlineModel.sound g⟩

/-- A derivation in the witness context passes all tests from the outer one.
This gives interpreted equality after hiding. It asserts no derivability there. -/
theorem hide (h : Proven (.eqLab L.wk t.wk u.wk B)) :
    Interpreted (.eqLab L t u B.ex) :=
  hide_iff.mpr (fun a => InlineModel.sound h a.wk)
end SSA.RecordObstruction.Inline

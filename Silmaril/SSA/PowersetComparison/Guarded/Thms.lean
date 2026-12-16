module

public import Silmaril.SSA.PowersetComparison.Guarded.Defs

import Silmaril.Proofs.SSA.PowersetComparison.Guarded

/-! Framed extension of the guarded comparison in Neel Krishnaswami's
powerset note §§5.3, 7.4. -/

public section

namespace Silmaril.SSA.PowersetComparison.Guarded

open _root_.SSA AssertionPowerset AssertionIdeas

variable {H : Type} [SepAlg H] {S : Sig} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
  (C : Spec H S) (t s : LTm S Γ L P) (U : C.Refine Γ P)

/-- With both endpoint triples, this guard on the direct translations
is equivalent to the framed equation on the original terms. -/
theorem equivalent_iff (Q : C.Refine Γ (.lab L)) :
    C.Equivalent t s U Q ↔ C.Correct t U Q ∧ C.Correct s U Q ∧
      State.act id (atInput C P U) (C.impl.interp t.D) =
        State.act id (atInput C P U) (C.impl.interp s.D) :=
  Proofs.equivalent_iff C t s U Q

variable {T : Abstract.Theory (State.tests H) (Ops H S)}

/-- C1 for the presentation by guarded indexed combinators. This class
fixes the assertion and pure interpretations. The guarded deduction rules
use pure uniformity. -/
theorem abstract_complete :
    Abstract.Der T (.gate (test C P U) ((symbols C).label t))
      (.gate (test C P U) ((symbols C).label s)) ↔
    ∀ M : Abstract.Model.{1,0,0,1} (State.tests H) (Ops H S), Abstract.Models M T →
      M.gate (Abstract.ctx_eq (symbols C) M (P.ext Γ) ▸ test C P U) (((symbols C).interpret M).interp t.D) =
      M.gate (Abstract.ctx_eq (symbols C) M (P.ext Γ) ▸ test C P U) (((symbols C).interpret M).interp s.D) :=
  Proofs.abstract_complete C t s U

/-- Instantiate the guarded deduction on the original powerset specification.
Agreement is tested on the precondition extended by every frame. -/
theorem sound (h : Abstract.Models (concrete H S) T)
    (d : Abstract.Der T (.gate (test C P U) ((symbols C).label t))
      (.gate (test C P U) ((symbols C).label s)))
    {Q : C.Refine Γ (.lab L)} (ht : C.Correct t U Q) (hs : C.Correct s U Q) :
    C.Equivalent t s U Q :=
  Proofs.sound C t s U h d ht hs

end Silmaril.SSA.PowersetComparison.Guarded

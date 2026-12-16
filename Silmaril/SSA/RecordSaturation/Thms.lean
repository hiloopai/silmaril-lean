module

public import Silmaril.SSA.RecordSaturation.Defs
public import Silmaril.SSA.BaseRecordEquality.Meet.Thms
import Silmaril.Proofs.SSA.RecordSaturation.Records

/-!
# Exact reductions for Neel Krishnaswami's base record equations

All statements use the original rules, unmodified terms, and arbitrary
contracts and effects. The converse direction uses both endpoint typings.
-/

public section

namespace SSA.RecordSaturation

open Ref BaseRuleRepair

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l k : S.LTy} {Sg : Specs I} {E : EffAlg I}
    {L K : LTyR I Γ l} {M Y : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
    {A : S.Ty} {B : LTyR I (A :: Γ) k}

/-- A derived equation holds at every stoup admitting both endpoints. -/
theorem change_exits (dt : Der Sg E (.lab .part L t (M.set .none)))
    (du : Der Sg E (.lab .part L u (M.set .none))) (d : Der Sg E (.eqLab K t u M)) :
    Der Sg E (.eqLab L t u M) :=
  Proofs.change_exits dt du d

theorem upward (M : LTyR I Γ k) : Upward (close M) := Proofs.upward M

/-- Exact derivability criterion. Framing with true needs no freshness
test. The reverse implication restores the given exit assertions. -/
theorem saturated_iff (dt : Der Sg E (.lab .part L t (M.set .none)))
    (du : Der Sg E (.lab .part L u (M.set .none))) :
    Der Sg E (.eqLab L t u M) ↔ Der Sg E (.eqLab (exits I Γ l) t u (close M)) :=
  Proofs.saturated_iff dt du

/-- Each target input may extend a different footprint of the old equation.
Only the new contract needs supplied endpoint typings. -/
theorem of_framed (dt : Der Sg E (.lab .part L t (M.set .none)))
    (du : Der Sg E (.lab .part L u (M.set .none))) (d : Der Sg E (.eqLab K t u Y))
    (h : ∀ γ x, M.at γ x ⊆ (close Y).at γ x) : Der Sg E (.eqLab L t u M) :=
  change_exits dt du (Proofs.on_subset h (d.frameEqLab .top))

theorem close_equation (d : TypedEquation Sg E L t u M) :
    TypedEquation Sg E (exits I Γ l) t u (close M) :=
  Proofs.close_equation d

theorem close_witness (d : TypedEquation Sg E L.wk t.wk u.wk B) :
    TypedEquation Sg E (exits I Γ l).wk t.wk u.wk (close B) :=
  Proofs.close_witness d

/-- Saturate the premises separately. Derivability of the final meet
is preserved and reflected. -/
theorem meet_iff (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u Y) :
    TypedEquation Sg E L t u (M.meet Y) ↔
      TypedEquation Sg E (exits I Γ l) t u ((close M).meet (close Y)) :=
  Proofs.meet_iff d e

/-- Saturate each witness fiber before hiding the witness. -/
theorem ex_iff (d : TypedEquation Sg E L.wk t.wk u.wk B) :
    TypedEquation Sg E L t u B.ex ↔ TypedEquation Sg E (exits I Γ l) t u (close B).ex :=
  Proofs.ex_iff d

/-- An observable cover of the closures suffices even when the
original two assertions cannot be distinguished by an observation. -/
theorem meet_closed_cover (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u Y)
    (h : BaseRecordEquality.Covered (close M) (close Y)) : TypedEquation Sg E L t u (M.meet Y) :=
  (meet_iff d e).mpr (BaseRecordEquality.meet_covered h (close_equation d) (close_equation e))

end SSA.RecordSaturation

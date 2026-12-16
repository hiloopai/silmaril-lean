module

public import Silmaril.SSA.RecordSaturation.Single.Defs
public import Silmaril.SSA.RecordSaturation.Thms
import Silmaril.Proofs.SSA.RecordSaturation.Witnesses

/-!
# One entry and one unrestricted exit suffice to test the original rules

New equivalences for Neel Krishnaswami's five standard contracts and
sequential effects. Terms may have arbitrary names, loops and ghosts.
Every derivation uses the original 123 rules without a restriction on
replacement. See the [guide](../README.md).
-/

public section

namespace SSA.RecordSaturation

open Ref SSA.Std HeapTypicality BaseRuleRepair RecordObstruction

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {A : sig.Ty} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    {B : LTyR (model N) (A :: Γ) k} {t u : RTm (model N) Γ l (.lab k)}

/-- Preserve and reflect any typed equation, keeping the whole clients
behind a stoup let. No substitution for a value variable in their proofs. -/
theorem single_iff (dt : Der (specs N) (effects N) (.lab .part L t (M.set .none)))
    (du : Der (specs N) (effects N) (.lab .part L u (M.set .none))) :
    Der (specs N) (effects N) (.eqLab L t u M) ↔
      Der (specs N) (effects N) (.eqLab (exits (model N) Γ (.arr l.erase)) (single t) (single u) (close M)) :=
  Proofs.single_iff dt du

/-- The given existential premise still holds with the packed exits
and a separate frame closure in each witness fiber. -/
theorem single_premise (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk B) :
    Der (specs N) (effects N)
      (.eqLab (exits (model N) Γ (.arr l.erase)).wk (single t).wk (single u).wk (close B)) :=
  Proofs.premise d

/-- The final equation before and after this change of interface. -/
theorem ex_single_iff (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk B) :
    Der (specs N) (effects N) (.eqLab L t u B.ex) ↔
      Der (specs N) (effects N)
        (.eqLab (exits (model N) Γ (.arr l.erase)) (single t) (single u) (close B).ex) :=
  Proofs.ex_single_iff d

/-- Exact for each original context and witness sort. Endpoint
typings at the single entry follow from the equation and existential typing. -/
theorem ex_failure_iff : ExFailure N Γ A ↔ SingleFailure N Γ A :=
  Proofs.ex_failure_iff

/-- Meet reduces to the same test with a single binary witness. -/
theorem meet_failure_iff : MeetFailure N Γ ↔ SingleFailure N Γ Bit :=
  Proofs.meet_bit_iff.trans ex_failure_iff

/-- Allow the context to vary. A failure with a witness of *any* sort
exists exactly when a single-entry, single-exit test fails for a location,
stored value, thread identifier or lock. Products may extend the context. -/
theorem base_failure_iff :
    (∃ Γ Y, ExFailure N Γ Y) ↔ ∃ Γ b, SingleFailure N Γ (.base b) :=
  Proofs.base_failure_iff

/-- In this context, testing just the stored-value sort suffices for
meet. The encoding uses the numerals zero and one. -/
theorem meet_of_value {U : LTyR (model N) Γ k} (h : ¬ SingleFailure N Γ (.base .val))
    (d : TypedEquation (specs N) (effects N) L t u M) (e : TypedEquation (specs N) (effects N) L t u U) :
    TypedEquation (specs N) (effects N) L t u (M.meet U) :=
  Proofs.presuppose (Proofs.numeric_meet (mt ex_failure_iff.mp h) d.equation e.equation)

end SSA.RecordSaturation

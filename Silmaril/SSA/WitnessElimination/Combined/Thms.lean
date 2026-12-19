module

public import Silmaril.SSA.WitnessElimination.Combined.Defs
public import Silmaril.SSA.WitnessElimination.Thms
public import Silmaril.SSA.WitnessPackets.Fresh.Thms
import Silmaril.Proofs.SSA.WitnessElimination.Combined

/-! # Finite witness expressions followed by a fresh cell

Independent proofs for Neel Krishnaswami's *ssa-v2*, base §4.11.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.WitnessElimination
open Ref SSA.Std BaseRuleRepair RecordSaturation RecordBasis HeapTypicality HandlerChains WitnessPackets.Fresh
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y Z : sig.Ty}
    {l : sig.LTy} {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P : Assn (model N) (A :: Y :: Γ)}

theorem pending_ex (P : Assn (model N) (A :: Y :: Γ)) (es : List (Tm sig .pure Γ Y)) :
    hidden (pending P es) = remaining P es := Proofs.pending_ex P es

/-- Additional region equations may occur in the client proof. Only
components missed by every expression need a fresh-address proof. -/
theorem combined (T : Specs (model N)) {φ : Fx} {b : SBase}
    {P : Assn (model N) (A :: .base b :: Γ)} (c : Code N A) (es : List (Tm sig .pure Γ (.base b)))
    (h : Enough (pending P es) Z)
    (d : TypedEquation (extended T) (effects N) L.wk t.wk u.wk (.arr A P φ)) :
    TypedEquation (extended T) (effects N) L t u (.arr A (hidden P) φ) :=
  Proofs.combined T c es h d

/-- The original label-record conclusion and its two partial typings.
All four base witness sorts, any entry grades, arbitrary client proofs. -/
theorem ex_entries (T : Specs (model N)) {b : SBase} {k : sig.LTy}
    {r s : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (.base b :: Γ) k} (h : Entries B)
    (d : TypedEquation (extended T) (effects N) L.wk r.wk s.wk B) :
    TypedEquation (extended T) (effects N) L r s B.ex :=
  Proofs.ex_entries T h d

/-- With an empty table, also for compound witness sorts, a failure
with outside names and a one-cell argument requires arbitrarily many
unsupplied dangling targets even after any finite list is tested. -/
theorem large_exceptions (c : Code N A) (out : Outside P) (d : EqAt L.wk t.wk u.wk P)
    (bad : ¬ EqAt L t u (hidden P)) (es : List (Tm sig .pure Γ Y)) (n : ℕ) :
    ∃ γ x w, w ∈ (remaining P es).sat (γ, x) ∧ n < (exceptions P γ x w).card :=
  Proofs.large_exceptions c out d bad es n

end SSA.WitnessElimination

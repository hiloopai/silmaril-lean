module

public import Silmaril.SSA.WitnessPackets.Defs
public import Silmaril.SSA.RecordSaturation.Names.Thms
import Silmaril.Proofs.SSA.WitnessPackets.Hide

/-!
# Existential hiding through a reversible ghost packet

New results for Neel Krishnaswami's original refined SSA equations.
See the [guide](README.md) for the derivation and its limits.
-/

public section

namespace SSA.WitnessPackets

open Ref SSA.Std HeapTypicality BaseRuleRepair RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {A Y Z : sig.Ty} {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Y :: Γ)}
  {φ : Fx} {t u : RTm (model N) Γ l (.lab (.arr A))}

/-- Hide the witness at one entry. There is no test on the exits, the terms
or the derivation. The witness need only expose the key, not the argument. -/
theorem ex_arrow {q : Packet N Γ A Z} (c : q.Covers P)
    (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk (.arr A P φ)) :
    TypedEquation (specs N) (effects N) L t u (.arr A (hidden P) φ) :=
  Proofs.ex_arrow c d

/-- Original §1.9 existential conclusion at a record covered leaf by leaf.
Intermediate terms may use the witness and change shape without restriction. -/
theorem ex {v w : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (Y :: Γ) k}
    (c : Covered B) (d : TypedEquation (specs N) (effects N) L.wk v.wk w.wk B) :
    TypedEquation (specs N) (effects N) L v w B.ex :=
  Proofs.ex c d

end SSA.WitnessPackets

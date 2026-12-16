module

public import Silmaril.SSA.EntryExchange.Defs
import Silmaril.Proofs.SSA.EntryExchange.Records
import Silmaril.Proofs.SSA.EntryExchange.Room

/-!
# Deriving record equations using the caller's own cells

New proofs for Neel Krishnaswami's *ssa-v2*, base §4.11 and theory §1.9.
The [guide](README.md) gives the input tests and their limits.
-/

public section

namespace SSA.EntryExchange

open Ref SSA.Std RecordBasis RecordSaturation HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {A B Y : sig.Ty} {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
    {V : LTyR (model N) (Y :: Γ) k}
    {v w : RTm (model N) Γ l (.lab k)} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P Q : Assn (model N) (A :: Γ)} {R : Assn (model N) (A :: Y :: Γ)}

/-- Invert the exchange without changing the environment. -/
theorem Exchange.reverse (e : Exchange N Γ A B) {γ x p y q}
    (h : e.Moves γ x p y q) : e.inverse.Moves γ y q x p :=
  Proofs.reverse e h

/-- Framing the exchanged word preserves functionality. -/
theorem Exchange.deterministic (e : Exchange N Γ A B) {γ x p y q z r}
    (h : e.Moves γ x p y q) (g : e.Moves γ x p z r) : y = z ∧ q = r :=
  Proofs.deterministic e h g

/-- An exchange sequence for a larger domain works on a restriction. -/
theorem Staged.mono (h : Staged Q) (s : P.Entails Q) : Staged P :=
  Proofs.smaller h s

/-- For any argument sort, two passes over the given variables suffice.
A name stored in several fields needs only one cell. -/
theorem Capacity.stage {slots : List (Var Γ (.base .loc))} (h : Capacity slots P) :
    Staged P :=
  Proofs.stage h

/-- The original existential label equation, including all projections.
Only the minimal admitted heaps need a sequence. -/
theorem ex (h : ExEntries V) (d : Der (specs N) (effects N) (.eqLab L.wk v.wk w.wk V)) :
    Der (specs N) (effects N) (.eqLab L v w V.ex) :=
  Proofs.ex h d

/-- Binary meet at unchanged exits. There is no alignment condition on
the two derivations, including any intermediate labels in transitivity. -/
theorem meet (h : MeetEntries M U) (d : Der (specs N) (effects N) (.eqLab L v w M))
    (g : Der (specs N) (effects N) (.eqLab L v w U)) :
    Der (specs N) (effects N) (.eqLab L v w (M.meet U)) :=
  Proofs.meet h d g

/-- Single-entry version on the union, with entry grades erased. -/
theorem meet_core (h : Staged (core P Q)) (d : EqAt L t u P) (g : EqAt L t u Q) :
    EqAt L t u (P.or Q) :=
  Proofs.meet_core h d g

/-- Single-entry version on the union over all witnesses. -/
theorem ex_basis (h : Staged (basis (hidden R))) (d : EqAt L.wk t.wk u.wk R) :
    EqAt L t u (hidden R) :=
  Proofs.ex_basis h d

/-- With room on the entire union there is no need to compute the core. -/
theorem meet_of_capacity {slots : List (Var Γ (.base .loc))} (h : Capacity slots (P.or Q))
    (d : EqAt L t u P) (g : EqAt L t u Q) : EqAt L t u (P.or Q) :=
  meet_core (h.stage.mono fun _ _ a => a.1.1.1.1) d g

/-- The old cells may be restored to different contents at different inputs.
The witness need not supply any name. -/
theorem ex_of_capacity {slots : List (Var Γ (.base .loc))} (h : Capacity slots (hidden R))
    (d : EqAt L.wk t.wk u.wk R) : EqAt L t u (hidden R) :=
  ex_basis (h.stage.mono fun _ _ a => a.1) d

end SSA.EntryExchange

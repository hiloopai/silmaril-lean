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

open Ref Nom SSA.Std RecordBasis RecordSaturation HeapTypicality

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

/-- The exchange is total, deterministic and nonblocking on owned inputs. -/
theorem Exchange.send (e : Exchange N Γ A B) (h : e.Enabled P) :
    Der (specs N) (effects N) (.lab .tot (.arr B (e.image P) .detNb) e.run (.arr A P .detNb)) :=
  Proofs.send e h

/-- The same receiver works on every image, even before checking enabledness. -/
theorem Exchange.receive (e : Exchange N Γ A B) (P : Assn (model N) (A :: Γ)) :
    Der (specs N) (effects N) (.lab .tot (.arr A P .detNb) e.inverse.run (.arr B (e.image P) .detNb)) :=
  Proofs.receive e P

/-- Round trip at the bare stoup with its original entry assertion. -/
theorem Exchange.restore (e : Exchange N Γ A B) (h : e.Enabled P) :
    EqAt (.arr A P .none) (.slet (.slet .stoup e.inverse.run) e.run) .stoup P :=
  Proofs.restore e h

/-- A change of argument and heap preserves and reflects the label equation.
The caller typings are needed in the reverse direction. -/
theorem Exchange.equation_iff (e : Exchange N Γ A B) (h : e.Enabled P)
    (dt : Der (specs N) (effects N) (.lab .part L t (.arr A P .none)))
    (du : Der (specs N) (effects N) (.lab .part L u (.arr A P .none))) :
    EqAt L t u P ↔ EqAt L (.slet t e.inverse.run) (.slet u e.inverse.run) (e.image P) :=
  ⟨Proofs.wrap e, Proofs.cancel e h dt du⟩

/-- An exchange sequence for a larger domain works on a restriction. -/
theorem Staged.mono (h : Staged Q) (s : P.Entails Q) : Staged P :=
  Proofs.smaller h s

/-- For any argument sort, two passes over the given variables suffice.
A name stored in several fields needs only one cell. -/
theorem Capacity.stage {slots : List (Var Γ (.base .loc))} (h : Capacity slots P) :
    Staged P :=
  Proofs.stage h

/-- One owned cell suffices if its word supplies the missing names.
Alternatively, its word may be visible in the context and at most
one distinct argument name missing. This is exact for the count test. -/
theorem Capacity.single_iff (s : Var Γ (.base .loc)) : Capacity [s] P ↔
    ∀ γ x w, w ∈ P.sat (γ, x) → ∃ v, w.val ((model N).val (.var s) γ) = some v ∧
      (supp (𝔸 := N) x ⊆ supp γ ∪ v.names ∨ (v.names ⊆ supp γ ∧ (supp (𝔸 := N) x \ supp γ).card ≤ 1)) :=
  Proofs.single_iff s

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

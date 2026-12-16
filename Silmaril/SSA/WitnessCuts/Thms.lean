module

public import Silmaril.SSA.WitnessCuts.Defs
import Silmaril.Proofs.SSA.WitnessCuts.Ordinary
import Silmaril.Proofs.SSA.WitnessCuts.Realize
import Silmaril.Proofs.SSA.WitnessCuts.Congruence

/-! # Witness-dependent transitivity in the derived record rule

New cut transformations for **Neel Krishnaswami**'s *ssa-v2*, base §1.9.
See the [guide](README.md) for the precise scope of the result.
-/

public section
namespace SSA.WitnessCuts
open Ref SSA.Std RecordDerivations BasePreservation.Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}
    {Y : sig.Ty} {X : LTyR (model N) (Y :: Γ) l} {B : LTyR (model N) (Y :: Γ) k} {p : Spine}

/-- Checking the complete label suffices at any spine. -/
theorem Nonallocating.clients (h : Nonallocating t) (p : Spine) : p.clients t :=
  Proofs.clients_of_nonallocating p h

/-- Ordinary λ_lab equality (including stoup β and fix laws) gives
a record leaf from just one partial typing. Allocation is allowed. -/
theorem record_of_leqv {s r : Lbl sig Γ l k} (e : LEqv s r)
    (a : Proven (.lab .part L (Conservativity.Sequential.embed (model N) s) (M.set .none))) :
    Outer RecordRule (.eqLab L (Conservativity.Sequential.embed (model N) s)
      (Conservativity.Sequential.embed (model N) r) M) := Proofs.ordinary e a

theorem Path.derive (d : Path p L t u M) : Proven (.eqLab L t u M) :=
  Proofs.erase d

/-- Full exposure is automatic on any outer structural or congruence path. -/
theorem align (d : Outer Congruence (.eqLab L t u M)) :
    spine t = spine u ∧ Path (spine t) L t u M :=
  Proofs.align d

/-- Localize arbitrary outer cuts through composition and recursion to
record comparisons. The result can be used under *any* scoped inference,
including uniqueness, simulation or a stoup β outside the segment. -/
theorem Path.localize (d : Path p X t.wk u.wk B) (a : p.clients t) (b : p.clients u) :
    Scoped (.eqLab X t.wk u.wk B) :=
  Proofs.localize d ⟨t, rfl⟩ ⟨u, rfl⟩ (Proofs.clients_ren Ren.wk a) (Proofs.clients_ren Ren.wk b)

/-- Hide the witness simultaneously at the stoup and at every entry. -/
theorem Path.hide (d : Path p X t.wk u.wk B) (a : p.clients t) (b : p.clients u) :
    Proven (.eqLab X.ex t u B.ex) :=
  RecordDerivations.hide (d.localize a b)

/-- The original §1.9 conclusion, at the original stoup and grades. -/
theorem Path.ex (d : Path p L.wk t.wk u.wk B) (a : p.clients t) (b : p.clients u) :
    Proven (.eqLab L t u B.ex) :=
  RecordDerivations.ex (d.localize a b)

/-- No explicit spine or agreement of the two derivations at any cut is needed. -/
theorem localize (d : Outer Congruence (.eqLab X t.wk u.wk B))
    (a : (spine t).clients t) (b : (spine u).clients u) : Scoped (.eqLab X t.wk u.wk B) :=
  let e := Proofs.align_wk d
  e.2.localize a (e.1.symm ▸ b)

theorem ex (d : Outer Congruence (.eqLab L.wk t.wk u.wk B))
    (a : (spine t).clients t) (b : (spine u).clients u) : Proven (.eqLab L t u B.ex) :=
  RecordDerivations.ex (localize d a b)

/-- Unbounded recursion and scheduler choice at either endpoint. The
intermediate labels, typing proofs and region equations are unrestricted. -/
theorem ex_nonallocating (d : Outer Congruence (.eqLab L.wk t.wk u.wk B))
    (a : Nonallocating t) (b : Nonallocating u) : Proven (.eqLab L t u B.ex) :=
  ex d (a.clients _) (b.clients _)

end SSA.WitnessCuts

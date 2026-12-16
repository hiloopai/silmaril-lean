module

public import Silmaril.SSA.BaseRuleRepair.Records.Thms
public import Silmaril.SSA.BasePreservation.Endpoints.Thms
public import Silmaril.SSA.BasePreservation.Live.Thms
import Silmaril.Proofs.SSA.BaseRuleRepair.StandardRecords

/-!
# Standard heap record equations through replacement

New proofs for Neel Krishnaswami's *ssa-v2*, base §4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair

open Nom Ref SSA.Std BaseStructure BasePreservation BasePreservation.Escape

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k : sig.LTy}
  {L : LTyR (model 𝔸) Γ l} {M N : LTyR (model 𝔸) Γ k} {t u : RTm (model 𝔸) Γ l (.lab k)}
  {A : sig.Ty} {B : LTyR (model 𝔸) (A :: Γ) k}

/-- For the original standard contracts, only the equations need
to cross the entry binders. All partial typings follow. -/
theorem meet_at_arguments (d : Proven (.eqLab L t u M)) (e : Proven (.eqLab L t u N))
    (h : ∀ C ∈ arguments k, Proven (wk C (.eqLab L t u M)))
    (h' : ∀ C ∈ arguments k, Proven (wk C (.eqLab L t u N))) :
    Proven (.eqLab L t u (M.meet N)) :=
  Proofs.meet_at_arguments d e h h'

/-- Ordinary weakening suffices at each argument sort. Exchange with
the witness preserves support and hence requires no further restriction. -/
theorem ex_at_arguments (d : Proven (.eqLab L.wk t.wk u.wk B))
    (h : ∀ C ∈ arguments k, Proven (wk C (.eqLab L.wk t.wk u.wk B))) :
    Proven (.eqLab L t u B.ex) :=
  Proofs.ex_at_arguments d h

/-- Meet through arbitrarily nested replacements admitted by the
input-sensitive or producer tests of `BasePreservation.Live`. -/
theorem meet_tracked (d : Live.Tracked (.eqLab L t u M)) (e : Live.Tracked (.eqLab L t u N)) :
    Proven (.eqLab L t u (M.meet N)) :=
  Proofs.meet_tracked d e

/-- The witness and arguments may all carry names. -/
theorem ex_tracked (d : Live.Tracked (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  Proofs.ex_tracked d

/-- A failed standard meet would force a failed replacement equation
in the full system, with exposed private support. -/
theorem meet_obstruction (d : Proven (.eqLab L t u M)) (e : Proven (.eqLab L t u N))
    (failed : ¬ Proven (.eqLab L t u (M.meet N))) : Nonempty (Obstruction 𝔸) :=
  Proofs.meet_obstruction d e failed

/-- The same necessary obstruction for a failed existential equation. -/
theorem ex_obstruction (d : Proven (.eqLab L.wk t.wk u.wk B))
    (failed : ¬ Proven (.eqLab L t u B.ex)) : Nonempty (Obstruction 𝔸) :=
  Proofs.ex_obstruction d failed

end SSA.BaseRuleRepair

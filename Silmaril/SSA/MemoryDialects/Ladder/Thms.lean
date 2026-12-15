module

public import Silmaril.SSA.MemoryDialects.Ladder.Defs
public import Silmaril.SSA.MemoryDialects.Simulation.Thms
public import Silmaril.SSA.MemoryDialects.History.Thms
import Silmaril.Proofs.SSA.MemoryDialects.Ladder

/-! # Base models, write/write UB and full conflict UB -/

public section
namespace Silmaril.SSA.MemoryDialects

variable {V O : Type} {M N : Observations V O} {p : RacePolicy}
  {es : List (Event V)} {o : O}

theorem firstRace_iff : Race p es ↔ ∃ pre e tail, es = pre ++ e :: tail ∧ FirstRace p pre e :=
  Proofs.SSA.MemoryDialects.firstRace_iff

theorem Observations.triggers_race (hit : M.triggers p es) : Race p es :=
  Proofs.SSA.MemoryDialects.triggers_race hit

/-- Vertical inclusion, in particular for SC, TSO and RA with write/write UB. -/
theorem Observations.base_le_ww (h : M.result es o) : M.completed .writes es o := .inl h

/-- On logs without a race the completed dialect returns precisely the base endpoints. -/
theorem Observations.completed_of_safe (safe : ¬ Race p es) :
    M.completed p es o ↔ M.result es o :=
  ⟨fun h => h.elim id (fun bad => (safe (Observations.triggers_race bad)).elim), Or.inl⟩

/-- A bridge only needs prefix and endpoint inclusion. -/
theorem Observations.Included.completed (sub : M.Included N) (h : M.completed p es o) :
    N.completed p es o :=
  Proofs.SSA.MemoryDialects.completed_mono sub h

theorem Observations.promote (closed : ∀ xs ys, M.feasible (xs ++ ys) → M.feasible xs)
    (h : M.completed .writes es o) : M.completed .conflicts es o :=
  Proofs.SSA.MemoryDialects.promote closed h

variable [DecidableEq V] {s s' : World V}

theorem sc_le_tso (s : World V) : (scObs s).Included (tsoObs s) :=
  Proofs.SSA.MemoryDialects.sc_le_tso s

theorem tso_le_ra (s : World V) : (tsoObs s).Included (raObs s) :=
  Proofs.SSA.MemoryDialects.tso_le_ra s

theorem ww_sc_le_tso (h : (scObs s).completed .writes es s') :
    (tsoObs s).completed .writes es s' := (sc_le_tso s).completed h

theorem ww_tso_le_ra (h : (tsoObs s).completed .writes es s') :
    (raObs s).completed .writes es s' := (tso_le_ra s).completed h

theorem ww_ra_le_full (h : (raObs s).completed .writes es s') : fullUB s es s' :=
  Proofs.SSA.MemoryDialects.ww_ra_le_full h

theorem full_tso_iff : (tsoObs s).completed .conflicts es s' ↔ fullUB s es s' :=
  Proofs.SSA.MemoryDialects.full_tso_iff

theorem full_ra_iff : (raObs s).completed .conflicts es s' ↔ fullUB s es s' :=
  Proofs.SSA.MemoryDialects.full_ra_iff

/-- A valid transfer certificate reduces even the most permissive rung to exact SC. -/
theorem Owns.full_iff {before after : Owners} (cert : Owns before es after) :
    fullUB s es s' ↔ (sc V).Path s es s' :=
  Observations.completed_of_safe (M := scObs s) ((raceFree_iff ..).mp (cert.raceFree _))

theorem allows_tso_ra {prefixes : List (Event V) → Prop}
    {result : Semantics.Operational.Outcome (Heap V)}
    (h : allows (tso V) p prefixes s.embed es result) :
    allows (ra V) p prefixes (History.initial s) es result :=
  Proofs.SSA.MemoryDialects.allows_tso_ra h

/-- For whole-program may-UB, the only extra premise for the top edge is
request admission. Earlier replies and the triggering request are fixed. -/
theorem allows_ra_full {prefixes : List (Event V) → Prop}
    {result : Semantics.Operational.Outcome (Heap V)} (admits : AdmitsRequests prefixes)
    (h : allows (ra V) p prefixes (History.initial s) es result) :
    allows (sc V) .conflicts prefixes s es result :=
  Proofs.SSA.MemoryDialects.allows_ra_full admits h

end Silmaril.SSA.MemoryDialects

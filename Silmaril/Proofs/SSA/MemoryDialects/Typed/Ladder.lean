module

public import Silmaril.SSA.MemoryDialects.Typed.Defs

public section
namespace Silmaril.Proofs.SSA.MemoryDialects.Typed

open _root_.SSA _root_.SSA.Nom
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed

variable {X : Type} [Nominal Nat X] {σ σ' : State X} {h h' : Store}
  {aux : Nat → Bool} {s s' : World Slot} {e : Event Slot} {es : List (Event Slot)}

private theorem reissue {e' : Event Slot} (same : SameRequest e' e)
    (issue : Issue aux σ h e σ' h') : ∃ τ w, Issue aux σ h e' τ w := by
  cases same with
  | exact => exact ⟨_, _, issue⟩
  | read =>
    cases issue with
    | read ht => exact ⟨_, _, .read ht⟩

theorem admits : AdmitsRequests (prefixes aux σ h) := by
  intro pre issued shown tail same
  induction pre generalizing σ h with
  | nil =>
    rintro ⟨_, _, log⟩
    cases log with
    | cons issue _ =>
      obtain ⟨_, _, issue'⟩ := reissue same issue
      exact ⟨_, _, .cons issue' .nil⟩
  | cons e pre ih =>
    rintro ⟨_, _, log⟩
    cases log with
    | cons issue rest =>
      obtain ⟨_, _, rest'⟩ := ih ⟨_, _, rest⟩
      exact ⟨_, _, .cons issue rest'⟩

theorem of_sc (b : Base) (p : Option RacePolicy) (path : (sc Slot).Path s es s') :
    b.observe p s es s' := by
  have base : (b.obs s).result es s' := by
    cases b with
    | sc => exact path
    | tso => exact (sc_le_tso s).2 _ _ path
    | ra => exact (tso_le_ra s).2 _ _ ((sc_le_tso s).2 _ _ path)
  cases p with
  | none => exact base
  | some _ => exact .inl base

theorem to_full {b : Base} {p : Option RacePolicy} (obs : b.observe p s es s') :
    fullUB s es s' := by
  have ww : (b.obs s).completed .writes es s' → fullUB s es s' := by
    cases b with
    | sc => exact fun h => ww_ra_le_full (ww_tso_le_ra (ww_sc_le_tso h))
    | tso => exact fun h => ww_ra_le_full (ww_tso_le_ra h)
    | ra => exact ww_ra_le_full
  rcases p with _ | (_ | _)
  · exact ww (.inl obs)
  · exact ww obs
  · cases b with
    | sc => exact obs
    | tso => exact full_tso_iff.mp obs
    | ra => exact full_ra_iff.mp obs

theorem collapse (drf : DRF aux σ h s) (log : prefixes aux σ h es)
    (obs : fullUB s es s') : (sc Slot).Path s es s' ∧ ¬ Race .conflicts es := by
  rcases obs with path | ⟨pre, issued, shown, tail, rfl, same, feasible, _, race⟩
  · exact ⟨path, drf es log ⟨_, path⟩⟩
  · exact (drf _ (admits pre issued shown tail same log) feasible race).elim

theorem feasible (drf : DRF aux σ h s) (log : prefixes aux σ h es) (b : Base)
    (ok : (b.obs s).feasible es) : (scObs s).feasible es ∧ ¬ Race .conflicts es := by
  have hRA : (raObs s).feasible es := by
    cases b with
    | sc => exact (tso_le_ra s).1 _ ((sc_le_tso s).1 _ ok)
    | tso => exact (tso_le_ra s).1 _ ok
    | ra => exact ok
  obtain ⟨r, path⟩ := hRA
  obtain ⟨w, endpt⟩ := History.endpoint_exists (History.reachable_finite path)
  obtain ⟨scPath, safe⟩ := collapse drf log (full_ra_iff.mp (.inl ⟨r, path, endpt⟩))
  exact ⟨⟨_, scPath⟩, safe⟩

end Silmaril.Proofs.SSA.MemoryDialects.Typed

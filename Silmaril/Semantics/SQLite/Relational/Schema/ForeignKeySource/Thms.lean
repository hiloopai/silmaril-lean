module

public import Silmaril.Semantics.SQLite.Relational.Schema.ForeignKeySource.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.BoundWrites.Thms

/-! Exact coverage relative to the supplied whole statements, and policy
agreement with the existing FK editor. -/

public section

namespace Silmaril.SQLite.Relational.Resolved.ForeignKeySource

open ForeignKey (Policy)
open ForeignKey.BoundWrites (Declarations Ready)

set_option maxHeartbeats 1000000 in
/-- Every combination of initial timing and the two actions is recoverable. -/
theorem roundtrip (p : Policy) : policy? (source p) = some p := by
  rcases p with ⟨t, d, u⟩
  cases t <;> cases d <;> cases u <;> rfl

theorem policy?_iff (rows : Sources) (p : Policy) :
    policy? rows = some p ↔ rows = source p := by
  refine ⟨fun h => ?_, fun h => h ▸ roundtrip p⟩
  unfold policy? at h
  simpa only [beq_iff_eq] using List.find?_some h

theorem source_injective : Function.Injective source := by
  intro p q same
  simpa [roundtrip] using congrArg policy? same

/-- Equality of entire lists. No key, policy or owner may be dropped or added. -/
theorem declarations?_iff (rows : Sources) (ds : Declarations) :
    declarations? rows = some ds ↔ ∃ p, rows = source p ∧ ds = declarations p := by
  simp only [declarations?, Option.map_eq_some_iff, policy?_iff, eq_comm (a := declarations _)]

theorem refusal_iff (rows : Sources) :
    declarations? rows = none ↔ ∀ p, rows ≠ source p := by
  simp [declarations?, Option.eq_none_iff_forall_not_mem, policy?_iff]

variable {L : Language} {s : Schema L} {ds : Declarations} {rows : Sources}

/-- Once the fixed tables admit the FK editor, every whole statement pair
in this profile supplies an accepted list without a cached policy. -/
theorem prepare_source (r : Ready s ds) (p : Policy) :
    ((declarations? (source p)).map fun keys =>
      (ForeignKey.BoundWrites.prepare? s keys).isSome) = some true := by
  rw [declarations?, roundtrip, Option.map_some, Option.map_some]
  exact congrArg some (ForeignKey.BoundWrites.policy_independent r p)

/-- With the same source the D2 editor cannot select a different policy. -/
theorem ready_source (r : Ready s ds) (h : declarations? rows = some ds) :
    rows = source r.config.policy ∧ ds = declarations r.config.policy := by
  obtain ⟨p, hs, hd⟩ := (declarations?_iff rows ds).1 h
  rw [ForeignKey.BoundWrites.config_of r p hd]
  exact ⟨hs, hd⟩

theorem ready_unique {other : Declarations} (r : Ready s ds) (r' : Ready s other)
    (h : declarations? rows = some ds) (h' : declarations? rows = some other) :
    r.config.policy = r'.config.policy :=
  source_injective ((ready_source r h).1.symm.trans (ready_source r' h').1)

end Silmaril.SQLite.Relational.Resolved.ForeignKeySource

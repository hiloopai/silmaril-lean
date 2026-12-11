module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch.Defs
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Batch.Coverage

/-! # Every selected claim in a successful batch holds at its source and native reading -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch
open Standard.VerifiedTargets.Emitted (Fields)

variable {t ss} {d : Standard.Linked t ss} {b : Reals.Inputs d} {rows : List Fields}
  {which : Elaboration.Key → Bool}

theorem lookup_unique (nd : (keys d which).Nodup)
    {q : Elaboration.Claim d.development.world} (hit : q ∈ d.development.claims) (on : which q.key) :
    d.development.claim? q.key = some q := Proofs.unique _ hit on nd

theorem ordered (ok : (check d b rows which).isOk) :
    (keys d which).Nodup ∧ List.Forall₂ (Compared d) (expected d which) rows := by
  cases e : check d b rows which with
  | error _ => rw [e] at ok; cases ok
  | ok v => exact v.property

/-- No fields can be missing or left over. Includes the additional HOL4 open reads. -/
theorem length_eq (ok : (check d b rows which).isOk) : (expected d which).length = rows.length :=
  (ordered ok).2.length_eq

theorem claim (ok : (check d b rows which).isOk)
    {q : Elaboration.Claim d.development.world} (h : q ∈ d.development.claims) (on : which q.key) :
    ∃ xs ∈ rows, Compared d (.claim q.key) xs ∧ q.run = true ∧ NativeHolds (t == .isabelle) xs :=
  Proofs.job (ordered ok).1 (ordered ok).2 h on

/-- Every named assertion in either module, including both fixed widths. -/
theorem complete (ok : (check d b rows numerical).isOk)
    {q : Elaboration.Claim d.development.world} (h : q ∈ d.development.claims)
    {label} (key : q.key = ["Num",label] ∨ q.key = ["Num_extra",label]) :
    ∃ xs ∈ rows, Compared d (.claim q.key) xs ∧ q.run = true ∧ NativeHolds (t == .isabelle) xs := by
  apply claim ok h
  rcases key with eq | eq <;> rw [eq] <;> rfl

/-- The actual assertion in its preceding world, before later extensions. -/
theorem origin (ok : (check d b rows which).isOk)
    {q : Elaboration.Claim d.development.world} (h : q ∈ d.development.claims) (on : which q.key) :
    @Core.Term.value _ q.origin.types _ _ q.origin.runtime q.checked.term Fin.elim0 = true := by
  obtain ⟨_,_,_,e,_⟩ := claim ok h on
  rw [Elaboration.Claim.run_origin] at e; exact e

open HOL4.FromLem in
/-- The represented source assertion is satisfied in both induced
institutions for any HOL4 allocation of names. -/
theorem targets (ok : (check d b rows which).isOk)
    {q : Elaboration.Claim d.development.world} (h : q ∈ d.development.claims) (on : which q.key)
    (V : Family.Supply) :
    Family.family.holds ⟨_,d.development.world.runtime⟩ (Family.claim V q) ∧
      (ToIsabelle.translate q.term.close).holds (ToIsabelle.expand ⟨_,d.development.world.runtime⟩) := by
  obtain ⟨_,_,_,e,_⟩ := claim ok h on
  exact ⟨(Adapter.hol4_run_iff q V).mpr e,(Adapter.isabelle_run_iff q).mpr e⟩

/-- For the two HOL4 exceptions the separately read raw term is required.
Use `Native.raw_eq`, `Native.criterion` and `Native.counterexample`
to interpret this exact function without fixing the inverse of zero. -/
theorem raw {d : Standard.Linked .hol ss} {b}
    (ok : (check d b rows which).isOk) (c : Claim) (h : c.key ∈ keys d which) :
    ∃ xs ∈ rows, Native.readOpen c xs = some (Native.raw c) :=
  Proofs.readRaw (ordered ok).2 c h

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch

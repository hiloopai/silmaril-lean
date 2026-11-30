module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Denotation.Defs
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.Thms
import Silmaril.Semantics.Elgot.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.DenotationProofs

open Diamond (Model Signature ValueSort sortValue)
open Blocks (Bank)
open Silmaril.Elgot.Part (Runs mem_run_iff)

universe u v w

variable {Data : Type u} {Op : Signature.{u, v} Data}
variable {regs : List (ValueSort Data)} {out : ValueSort Data}
variable {p : Program Op regs out} {m : Model.{u, v, w} Op}
variable {old : Bank (regs := regs) m} {value : sortValue m.value out}

private theorem source_of_runs {result : ULift.{u} (sortValue m.value out)}
    (run : Runs (p.iterationBody m) old result) :
    ∃ fuel, p.source.runFrom m fuel 1 old = some result.down := by
  induction run with
  | @done start returned taken =>
    cases step : p.step m start with
    | inl word =>
      have equal : returned = ULift.up word := by simpa [Program.iterationBody, step] using taken
      subst returned
      exact ⟨1, by rw [Program.source_header, step]⟩
    | inr feedback => simp [Program.iterationBody, step] at taken
  | @more start next returned taken _ ih =>
    cases step : p.step m start with
    | inl word => simp [Program.iterationBody, step] at taken
    | inr feedback =>
      have equal : next = feedback.2 := by simpa [Program.iterationBody, step] using taken
      subst next
      obtain ⟨fuel, found⟩ := ih
      exact ⟨fuel + 2 + 1, by simpa [Program.source_header, step] using found⟩

private theorem runs_of_source (fuel : Nat)
    (found : p.source.runFrom m fuel 1 old = some value) :
    Runs (p.iterationBody m) old (ULift.up value) := by
  induction fuel using Nat.strong_induction_on generalizing old with
  | ind fuel ih =>
    cases fuel with
    | zero => cases found
    | succ fuel =>
      rw [Program.source_header] at found
      cases step : p.step m old with
      | inl word =>
        simp only [step, Option.some.injEq] at found
        subst word
        exact .done (by simp [Program.iterationBody, step])
      | inr feedback =>
        exact .more (a' := feedback.2) (by simp [Program.iterationBody, step])
          (ih (fuel - 2) (Nat.lt_succ_of_le (Nat.sub_le ..)) (by simpa [step] using found))

theorem mem_denote_iff_native (p : Program Op regs out) (m : Model.{u, v, w} Op)
    (input : Bank (regs := regs) m) (value : sortValue m.value out) :
    value ∈ p.denote m input ↔ ∃ fuel, p.source.runFrom m fuel 0 input = some value := by
  rw [Program.denote, Part.mem_map_iff]
  constructor
  · rintro ⟨lifted, member, rfl⟩
    obtain ⟨fuel, found⟩ := source_of_runs ((mem_run_iff _ _ lifted).mp member)
    exact ⟨fuel + 1, (p.source_entry m fuel input).trans found⟩
  · rintro ⟨fuel, found⟩
    cases fuel with
    | zero => cases found
    | succ fuel =>
      rw [Program.source_entry] at found
      exact ⟨ULift.up value, (mem_run_iff _ _ _).mpr (runs_of_source fuel found), rfl⟩

theorem denote_eq_none_iff (p : Program Op regs out) (m : Model.{u, v, w} Op)
    (input : Bank (regs := regs) m) :
    p.denote m input = Part.none ↔ ∀ fuel, p.source.runFrom m fuel 0 input = none := by
  rw [Part.eq_none_iff]
  constructor
  · intro absent fuel
    cases found : p.source.runFrom m fuel 0 input with
    | none => rfl
    | some value =>
      exact (absent value ((mem_denote_iff_native p m input value).mpr ⟨fuel, found⟩)).elim
  · rintro exhausted value member
    obtain ⟨fuel, found⟩ := (mem_denote_iff_native p m input value).mp member
    rw [exhausted fuel] at found
    cases found

theorem denote_eq_none_of_backedge_invariant (p : Program Op regs out) (m : Model.{u, v, w} Op)
    (input : Bank (regs := regs) m) (invariant : Bank (regs := regs) m → Prop)
    (initial : invariant (p.preheader.eval m input))
    (continues : ∀ old, invariant old → ∃ side next, p.step m old = .inr (side, next) ∧ invariant next) :
    p.denote m input = Part.none := by
  have excludes {start} {result : ULift.{u} (sortValue m.value out)}
      (run : Runs (p.iterationBody m) start result) : invariant start → False := by
    induction run with
    | @done start _ taken =>
      intro holds
      obtain ⟨side, next, step, _⟩ := continues start holds
      simp [Program.iterationBody, step] at taken
    | @more start next _ taken _ ih =>
      intro holds
      obtain ⟨side, successor, step, nextHolds⟩ := continues start holds
      have equal : next = successor := by simpa [Program.iterationBody, step] using taken
      exact ih (equal.symm ▸ nextHolds)
  rw [Part.eq_none_iff]
  intro value member
  obtain ⟨lifted, returned, _⟩ := (Part.mem_map_iff _).mp member
  exact excludes ((mem_run_iff _ _ lifted).mp returned) initial

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.TwoBackedges.DenotationProofs

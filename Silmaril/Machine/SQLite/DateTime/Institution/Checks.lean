module

public import Silmaril.Machine.SQLite.DateTime.Institution.Thms

/-! These checks use a toy evaluator for the abstract adapter. -/

namespace Silmaril.Machine.SQLite.DateTime.Institution

open CategoryTheory Silmaril.Logic.Institution

private def dateOnly : Signature := {.date}
private def calendar : Signature := {.date, .time}
private def formatting : Signature := {.date, .strftime}

private def Call : FunctionName → Type
  | .date => Bool
  | .strftime => String
  | _ => Unit

private structure Context where
  statementClock : Nat
  localOffset : Nat → Except Unit Nat

private abbrev Outcome := Except String (Option Nat)

private def evalTime (context : Context) : Nat := context.statementClock + 1

private def evaluate : (f : FunctionName) → Context → Call f → Outcome → Prop
  | .date, context, useLocaltime, outcome =>
      bif useLocaltime then
        ∃ offset, context.localOffset (evalTime context) = .ok offset ∧
          outcome = .ok (some (evalTime context + offset))
      else outcome = .ok (some (evalTime context))
  | .time, context, _, outcome => outcome = .ok (some (evalTime context))
  | .strftime, _, _, outcome => outcome = .ok none ∨ outcome = .error "format error"
  | _, _, _, _ => False

private def full : Model Set.univ Context Call Outcome := Model.ofEvaluator _ evaluate
private def clock : Context := ⟨7, fun _ => .ok 5⟩
private def failedOracle : Context := ⟨7, fun _ => .error ()⟩

private theorem dateInCalendar : dateOnly ⊆ calendar := by
  simp [dateOnly, calendar]

private def dateQuery : Sentence dateOnly Context Call Outcome :=
  .conj (.atom ⟨⟨.date, by simp [dateOnly]⟩, clock, true, .ok (some 13)⟩)
    (.neg (.atom ⟨⟨.date, by simp [dateOnly]⟩, clock, false, .ok none⟩))

-- The singleton can observe a date call whose evaluator still uses the time computation.
private theorem dateQuery_holds : dateQuery.Holds (full.reduct (Set.subset_univ dateOnly)) :=
  ⟨⟨5, rfl, rfl⟩, by
    intro h
    change (Except.ok none : Outcome) = Except.ok (some 8) at h
    cases h⟩

example : (room calendar Context Call Outcome).Sat
    (Discrete.mk (full.reduct (Set.subset_univ calendar)))
    ((corridor Context Call Outcome dateInCalendar).sen dateQuery) :=
  ((corridor Context Call Outcome dateInCalendar).sat _ dateQuery).2 dateQuery_holds

-- An oracle failure can leave the relation without any SQL observation.
example (outcome : Outcome) :
    ¬ (full.reduct (Set.subset_univ dateOnly)).eval
      ⟨.date, by simp [dateOnly]⟩ failedOracle true outcome := by
  rintro ⟨offset, h, _⟩
  change Except.error () = Except.ok offset at h
  cases h

-- Distinct SQL observations can coexist for one call and context.
example : (full.reduct (Set.subset_univ formatting)).eval
      ⟨.strftime, by simp [formatting]⟩ clock "%Y" (.ok none) ∧
    (full.reduct (Set.subset_univ formatting)).eval
      ⟨.strftime, by simp [formatting]⟩ clock "%Y" (.error "format error") :=
  ⟨Or.inl rfl, Or.inr rfl⟩

example : IsEmpty (Atom (∅ : Signature) Context Call Outcome) :=
  ⟨fun a => a.function.property⟩

example : (room dateOnly Context Call Outcome).Sat
    (Discrete.mk (full.reduct (Set.subset_univ dateOnly)))
    ((corridor Context Call Outcome (Set.empty_subset dateOnly)).sen .truth) := trivial

example : calendar ∩ formatting = dateOnly := by
  ext f
  cases f <;> simp [calendar, formatting, dateOnly]

-- Both routes out of the intersection translate sentences and reduce models identically.
example (φ : Sentence (calendar ∩ formatting) Context Call Outcome) :
    (φ.translate Set.inter_subset_left).translate (Set.subset_univ calendar) =
      (φ.translate Set.inter_subset_right).translate (Set.subset_univ formatting) := by
  rw [← Sentence.translate_comp, ← Sentence.translate_comp]

example : (full.reduct (Set.subset_univ calendar)).reduct (S := calendar ∩ formatting)
      Set.inter_subset_left =
    (full.reduct (Set.subset_univ formatting)).reduct Set.inter_subset_right := rfl

end Silmaril.Machine.SQLite.DateTime.Institution

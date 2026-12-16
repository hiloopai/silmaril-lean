module

public import Silmaril.Dwarf.Macros.Directives

public section
namespace Silmaril.Proofs.Dwarf.Macros
open Silmaril.Dwarf.Macros Silmaril.Dwarf.Macros.Directives

theorem step_iff (main : Nat) (s t : State) (a : Action) :
    step main s a = some t ↔ Step main s a t := by
  constructor
  · intro ok
    cases a <;> simp only [step] at ok <;> split at ok <;> try contradiction
    all_goals cases Option.some.inj ok
    · rename_i h
      exact .define h.1 h.2
    · rename_i h
      exact .undefine h.1 h.2
    · rename_i h
      exact .enter h.1 h.2
    · apply Step.leave
      cases hs : s.stack <;> simp_all
  · intro h
    cases h <;> simp_all [step]

theorem fold_iff (main : Nat) (s t : State) (script : List Action) :
    script.foldlM (step main) s = some t ↔ Executes main s script t := by
  induction script generalizing s with
  | nil =>
    constructor
    · intro eq
      cases Option.some.inj eq
      exact .nil _
    · intro h
      cases h
      rfl
  | cons a rest ih =>
    rw [List.foldlM_cons]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, step_iff, ih]
    constructor
    · rintro ⟨_, head, tail⟩
      exact .cons head tail
    · intro h
      cases h with
      | cons head tail => exact ⟨_, head, tail⟩

theorem lookup_lastWrite {primary : Nat} {s t : State} {script : List Action}
    (exec : Executes primary s script t) (name : Text) :
    t.lookup name = (lastWrite name script).getD (s.lookup name) := by
  induction exec with
  | nil => rfl
  | @cons s mid t a rest head _ ih =>
    rw [ih, lastWrite]
    cases lastWrite name rest with
    | some _ => rfl
    | none =>
      change mid.lookup name = (a.write name).getD (s.lookup name)
      cases head <;> simp only [Action.write, State.bind, Option.getD_none]
      all_goals split <;> rfl

theorem check_iff (spelling : Spelling) (primary : Nat) (events : List Resolved)
    (script : List Action) (s : State) :
    check spelling primary events script = some s ↔ Models spelling primary events script s := by
  by_cases eq : events = script.map (·.spell spelling)
  · simp [check, Models, eq, Option.bind_eq_some_iff, fold_iff]
  · simp [check, Models, eq]

end Silmaril.Proofs.Dwarf.Macros

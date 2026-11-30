module

public import Silmaril.Servers.Redis.Syntax.Defs

public section

namespace Silmaril.Proofs.Servers.Redis

open Silmaril.Servers.Redis Syntax

private theorem name_iff (word : Bytes) (name : CommandName) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro found
    exact of_decide_eq_true (List.find?_some (p := fun n => decide (word = CommandName.token n))
      found)
  · intro equal
    subst word
    cases name <;> decide

private theorem command_iff (name : CommandName) (args : List Bytes) (command : Command) :
    command? name args = some command ↔ name = command.name ∧ args = arguments command := by
  cases name <;> cases command <;> cases args with
  | nil => simp [command?, Command.name, arguments]
  | cons arg rest =>
    cases rest with
    | nil => simp [command?, Command.name, arguments]
    | cons arg' rest =>
      cases rest <;> simp [command?, Command.name, arguments]

theorem parse_iff (argv : List Bytes) (command : Command) :
    parse argv = .ok command ↔ Parses argv command := by
  cases argv with
  | nil => simp [parse, Parses]
  | cons word args =>
    have grammar : Parses (word :: args) command ↔
        foldName word = command.name.token ∧ args = arguments command := by
      constructor
      · rintro ⟨_, equal, consEq⟩
        cases consEq
        exact ⟨equal, rfl⟩
      · rintro ⟨equal, rfl⟩
        exact ⟨word, equal, rfl⟩
    rw [grammar, parse]
    constructor
    · intro parsed
      split at parsed
      · contradiction
      · rename_i name hName
        split at parsed
        · contradiction
        · rename_i matched hArgs
          obtain rfl := Except.ok.inj parsed
          obtain ⟨rfl, argsEq⟩ := (command_iff _ _ _).mp hArgs
          exact ⟨(name_iff _ _).mp hName, argsEq⟩
    · rintro ⟨wordEq, argsEq⟩
      rw [(name_iff _ _).mpr wordEq]
      simp [(command_iff _ _ _).mpr ⟨rfl, argsEq⟩]

end Silmaril.Proofs.Servers.Redis

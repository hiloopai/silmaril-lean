module

public import Silmaril.Servers.Redis.WireHistory.Lcs.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Lcs

open Silmaril.Servers.Redis
open Data.Lcs (Config Error readInput prepare)

theorem wrong_type_first (config : Config) (store : Data.Store) (left right : Key)
    (minimum : Option Int)
    (bad : readInput store left = .error .nonStringKey ∨
      readInput store right = .error .nonStringKey) :
    prepare config store left right minimum = .error .nonStringKey := by
  rcases bad with bad | bad
  · simp [prepare, bad, bind, Except.bind]
  · cases input : store.getString left with
    | error error =>
      have leftBad : readInput store left = .error .nonStringKey := by
        simp [readInput, input]
      simp [prepare, leftBad, bind, Except.bind]
    | ok bytes =>
      have leftReady : readInput store left = .ok (bytes.getD []) := by
        simp [readInput, input]
      simp [prepare, leftReady, bad, bind, Except.bind]

theorem invalid_minimum_before_workspace (config : Config) (store : Data.Store)
    (left right : Key) (a b operand : Bytes) {error : Data.Error}
    (readLeft : readInput store left = .ok a) (readRight : readInput store right = .ok b)
    (invalid : Data.Strings.parseInt64 operand = .error error) :
    prepare config store left right (some (LcsArgv.minimum operand)) = .error .invalidMinMatchLen := by
  simp only [prepare, readLeft, readRight, LcsArgv.minimum, invalid, Except.toOption,
    Option.getD_none, Option.getD_some, bind, Except.bind]
  rfl

end Silmaril.Proofs.Servers.Redis.WireHistory.Lcs

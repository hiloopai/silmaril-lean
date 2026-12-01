module

public import Silmaril.Servers.Redis.Data.SortedSets.ScoreObservation.Defs
import Mathlib.Data.List.Basic

public section

namespace Silmaril.Proofs.Servers.Redis.Data.SortedSets.ScoreObservation

open Silmaril.Servers.Redis.Data.SortedSets.ScoreObservation

theorem item_injective : Function.Injective item := by
  intro a b same
  cases a <;> cases b <;> simp_all [item]

theorem reply_injective : Function.Injective reply := by
  intro a b same
  have items := List.map_injective_iff.mpr item_injective
  cases a with
  | single a =>
    cases b with
    | single b => exact congrArg _ (item_injective same)
    | multiple b => cases a <;> simp_all [reply, item]
  | multiple a =>
    cases b with
    | single b => cases b <;> simp_all [reply, item]
    | multiple b => simpa [reply, items.eq_iff] using same

end Silmaril.Proofs.Servers.Redis.Data.SortedSets.ScoreObservation

module

public import Silmaril.Languages.Starlark.Functions.Builtins.Report.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Report

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions (Actual)
open Silmaril.Languages.Starlark.Functions.Builtins.Report

theorem call_iff (actual : Actual) (state : State) (out : Outcome Value) :
    Calls actual state out ↔ call actual state = out := by
  constructor
  · intro h
    cases h with
    | arity wrong =>
      cases hp : actual.positional with
      | nil => simp [call, hp]
      | cons value rest => cases rest <;> simp_all [call]
    | renderFault args rendered => simp [call, args, rendered]
    | missing args rendered sink => simp [call, args, rendered, emit, sink]
    | full args rendered sink bound => simp [call, args, rendered, emit, sink, Nat.not_lt.mpr bound]
    | wrote args rendered sink bound => simp [call, args, rendered, emit, sink, bound]
  · rintro rfl
    cases hp : actual.positional with
    | nil => simpa [call, hp] using (Calls.arity (actual := actual) (state := state) (by simp [hp]))
    | cons value rest =>
      cases rest with
      | cons next rest =>
        simpa [call, hp] using (Calls.arity (actual := actual) (state := state) (by simp [hp]))
      | nil =>
        cases hr : payload state.heap value with
        | error error =>
          simpa [call, hp, hr] using
            (Calls.renderFault (state := state) hp hr)
        | ok bytes =>
          cases hs : state.reports with
          | none => simpa [call, hp, hr, emit, hs] using
              (Calls.missing hp hr hs)
          | some trace =>
            by_cases bound : trace.size < limit
            · simpa [call, hp, hr, emit, hs, bound] using
                (Calls.wrote hp hr hs bound)
            · simpa [call, hp, hr, emit, hs, bound] using
                (Calls.full hp hr hs (Nat.le_of_not_lt bound))

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Report

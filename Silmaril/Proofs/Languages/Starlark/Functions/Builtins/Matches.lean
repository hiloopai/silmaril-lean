module

public import Silmaril.Languages.Starlark.Functions.Builtins.Matches.Operational.Defs
public import Silmaril.Semantics.Accept.LinearRegex.Thms

@[expose] public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Matches

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins.Matches

private theorem search_iff (p : Pattern) (chars : List Char) :
    p.search chars = true ↔ p.Accepts chars := Accept.LinearRegex.search_iff ..

theorem call_iff (actual : Actual) (state : State) (out : Outcome Value) :
    Calls actual state out ↔ call actual state = out := by
  constructor
  · intro ran
    cases ran with
    | argument h => simp [call, result, h, Bind.bind, Except.bind]; rfl
    | rejected h u => simp [call, result, h, u, Bind.bind, Except.bind]; rfl
    | @checked p s pat chars b h u hb =>
      have eq : pat.search chars = b := by
        have iff := (search_iff pat chars).trans hb.symm
        cases e : pat.search chars <;> cases b <;> simp_all
      simp [call, result, h, u, Bind.bind, Except.bind, eq]; rfl
  · intro eq
    subst out
    cases h : unpack actual with
    | error =>
      simp only [call, result, h, Bind.bind, Except.bind]
      exact Calls.argument h
    | ok pair =>
      obtain ⟨p, s⟩ := pair
      cases u : prepare p s with
      | error =>
        simp only [call, result, h, u, Bind.bind, Except.bind]
        exact Calls.rejected h u
      | ok parsed =>
        obtain ⟨pat, chars⟩ := parsed
        exact by simpa [call, result, h, u, Bind.bind, Except.bind, fromExcept, Pure.pure, Except.pure, EStateM.pure]
          using Calls.checked (state := state) h u (search_iff pat chars)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Matches

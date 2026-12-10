module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Example
meta import Lean.Elab.Tactic

namespace Silmaril.Logic.Lem.ToIsabelle.Boolean.Example.Proofs

open Core Elaboration

private theorem ok_get {α : Type _} (s : Check α) (h : s.toOption.isSome) :
    s = .ok (s.toOption.get h) := by
  cases s with | error => cases h | ok => rfl

private theorem proved {w : World} (c : Claim w) (e : w = extended)
    (h : (e ▸ c : Claim extended).term = assertion) (T : TypeModel) :
    @Claim.value _ T c = true := by
  cases e
  change c.term = assertion at h
  rw [Claim.value, h]
  exact by_eq T true (!false)

private theorem proved_run {w : World} (c : Claim w) (e : w = extended)
    (h : (e ▸ c : Claim extended).term = assertion) : c.run = true := by
  cases e
  exact proved c rfl h extended.types

private theorem link {fs} (parsed : parseSources sources = .ok fs)
    {b : Build .isabelle registry Library.Boolean.world fs}
    (linked : build .isabelle registry Library.Boolean.world fs.length fs = .ok b)
    {c : Claim b.world} (hc : b.claim? ["Transport", "equality_use"] = some c)
    (decl : declaration b = some (["Transport", "by_eq"], ⟨scheme, definition⟩))
    (kind : c.kind = .assertion) (e : b.world = extended)
    (h : (e ▸ c : Claim extended).term = assertion) : Verified registry :=
  ⟨fs, b, parsed, linked, decl, e, c, hc, kind, h, proved_run c e h, fun T =>
    ⟨proved c e h T, (claim_valid_iff T c).mpr (proved c e h T)⟩⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
public theorem verified : Verified registry := by
  have parsed : parseSources sources = parseSources sources := rfl
  conv at parsed => rhs; cbv
  refine link parsed (ok_get _ (by decide +kernel))
    (Option.some_get (by decide +kernel)).symm ?_ ?_ ?_ ?_
  all_goals
    run_tac Lean.Elab.Tactic.liftMetaTactic1 fun g => do
      let some (_, _, rhs) := (← Lean.Meta.whnf (← g.getType)).eq? | throwError "expected equality"
      g.assign (← Lean.Meta.mkEqRefl rhs)
      return none

end Silmaril.Logic.Lem.ToIsabelle.Boolean.Example.Proofs

module
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Standard.Examples.Defs
import all Silmaril.Logic.Lem.Datatype.Adapter.Defs
import all Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Resolver
import all Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Prepare
import all Silmaril.Logic.Lem.Sugar.Adapter.Check
import all Silmaril.Logic.Lem.Sugar.Adapter.Hints
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Silmaril.Logic.Lem.Sugar.Source.Check

namespace Silmaril.Logic.Lem.Standard.Examples.Proofs
open Elaboration (Sources parseSources)

private def values {t ss} (d : Linked t ss) := d.development.claims.map fun c => (c.key, c.run)
private def results (ss : Sources) := (linkSources .hol ss).toOption.map values
private theorem replay {ss : Sources} {fs : List Surface.File} (hp : parseSources ss = .ok fs) :
    results ss = ((linkFiles .hol fs).toOption.map fun d => d.2.claims.map fun c => (c.key, c.run)) := by
  unfold results linkSources
  split <;> rename_i h
  · rw [hp] at h; cases h
  · rw [hp] at h; cases h
    cases linkFiles .hol fs <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem result : results sources = some [(["Test", "hit"], true), (["Test", "miss"], false)] := by
  have hp : parseSources sources = parseSources sources := rfl
  conv at hp => rhs; cbv
  rw [replay hp]
  decide +kernel

public theorem linked : ∃ d, linkSources .hol sources = .ok d ∧
    (d.development.claims.map fun c => (c.key, c.run)) = [(["Test", "hit"], true), (["Test", "miss"], false)] := by
  have h := result
  unfold results at h
  cases e : linkSources .hol sources with
  | error err => rw [e] at h; cases h
  | ok d =>
    rw [e] at h
    exact ⟨d, rfl, Option.some.inj h⟩

end Silmaril.Logic.Lem.Standard.Examples.Proofs

module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Examples.Defs

namespace Silmaril.Logic.Lem.Recursion.Source.Examples.Proofs

open Elaboration (linkFilesWith parseSources)

private theorem verified_of {fs} (parsed : parseSources sources = .ok fs) (occ : Occurrence fs)
    (result : ((linkFilesWith (policy .hol) Core.TypeModel.unit (hooks .hol _) fs).toOption.bind
      fun b => (b.claim? ["All", "p"]).map (·.run)) = some false) :
    ∃ d, linked = .ok d ∧ Occurrence d.inputs ∧
      ∃ c, d.development.claim? ["All", "p"] = some c ∧ c.run = false := by
  cases e : linkFilesWith (policy .hol) Core.TypeModel.unit (hooks .hol _) fs with
  | error => rw [e] at result; cases result
  | ok b =>
    simp only [e, Except.toOption, Option.bind_some] at result
    obtain ⟨c, hc, hv⟩ := Option.map_eq_some_iff.mp result
    refine ⟨⟨fs, parsed, b⟩, ?_, occ, c, hc, hv⟩
    unfold linked Elaboration.linkSourcesWith
    split
    · rename_i err hh; rw [parsed] at hh; cases hh
    · rename_i xs hh
      cases Except.ok.inj (hh.symm.trans parsed)
      rw [e]
      rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
public theorem verified :
    ∃ d, linked = .ok d ∧ Occurrence d.inputs ∧
      ∃ c, d.development.claim? ["All", "p"] = some c ∧ c.run = false := by
  have parsed : parseSources sources = parseSources sources := rfl
  conv at parsed => rhs; cbv
  apply verified_of parsed
  · refine ⟨_, _, ⟨_, .head _, "All", ?_, .tail .head⟩, rfl⟩
    decide +kernel
  · decide +kernel

end Silmaril.Logic.Lem.Recursion.Source.Examples.Proofs

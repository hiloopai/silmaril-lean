module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Read
import Silmaril.Logic.Lem.Development.Examples.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # A runtime expansion that fails in another admitted implementation -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Tests
open Core Elaboration Lem.Development.Examples.Open
open scoped Shallow

private def p : Surface.Path := ⟨⟨default, "input"⟩, []⟩
private def decl : Surface.DeclNode :=
  .value (.inline .all ⟨.function p.root [⟨default, .wild⟩], none, ⟨default, .lit (.bool true)⟩⟩)
private def ns : Namespace :=
  .table ["A"] [("input", ["A", "input"])] [] { sources := [(["A", "input"], decl)] }
private def w := imports.replace ["A", "input"] alternate

private theorem included : alternateLaw ∈ equations w .hol ns :=
  ⟨p, ["A", "input"], .value (by lem_rfl), by lem_rfl, alternate, by lem_rfl, rfl⟩

example : ToHOL.family.holds ⟨w.types, w.runtime⟩ alternateLaw := runtime_equations _ included

-- The contract also admits the identity at the imported symbol.
example : ∃ M ∈ imported.admitted, ¬ (letI := M.types
    ∀ (ps : List String) (δ : TyEnv ps.length),
      Realizes (X := Form w .hol ns ps) M.terms δ code ready (meaning (w := w) M.terms δ)) := by
  obtain ⟨M, h, no⟩ := alternate_fails
  exact ⟨M, h, fun ok => no ((realizes_iff (w := w) M).mp ok _ included)⟩

private def check (marked : Bool) (ls : List String) (answer : Bool) :=
  let scope := if marked then ns else Namespace.mk ["A"] [("input", ["A", "input"])] []
  let t : Term w.frag (fun _ : Fin ls.length => .bool) (.arr .bool .bool : Ty 0) := .lam (.bool answer)
  (reference? .hol (ps := []) (ls := ls) scope p t).isSome

example : check true [] true = true := by lem_rfl
example : check true ["input"] true = false := by lem_rfl
example : check false [] true = false := by lem_rfl
example : check true [] false = false := by lem_rfl

run_cmd do
  for n in [``proposer, ``licensed, ``realizes_iff, ``admitted, ``realizesAt] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Tests

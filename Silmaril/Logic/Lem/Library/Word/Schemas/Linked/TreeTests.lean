module

import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Trees
import all Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Distinguishing source identity from semantic agreement -/

namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked.TreeTests
open Elaboration CrossTarget Reconstruction.Expression.Read.Combined
open scoped Shallow
set_option maxRecDepth 32768

private def shared := lem_files% ["word.lem" =>
  "val id : bool -> bool
   let id x = x
   assert ok : id true"]
private def different := lem_files% ["word.lem" =>
  "val id : bool -> bool
   let {hol} id x = x
   let {isabelle} id y = y
   assert ok : id true"]

private def hl := shared.standard .hol (by lem_rfl)
private def il := shared.standard .isabelle (by lem_rfl)
private def altH := different.standard .hol (by lem_rfl)
private def altI := different.standard .isabelle (by lem_rfl)

private theorem types : (world hl).types = (world il).types := by lem_rfl
private theorem other : (world altH).types = (world altI).types := by lem_rfl
private def k := ["Word", "id"]

private def batch := definitions hl il types ⟨[], []⟩ 8

private theorem idPair : SameDefinition hl il k :=
  (Shallow.success batch (by lem_rfl)).val.down k (by
    rw [show (definitionKeys hl).filter (definitionKeys il).contains = [k] by lem_rfl]
    exact .head _)

example : (Compound.savedPair? [] other k).isSome := by lem_rfl
example : (definitions altH altI other ⟨[], []⟩ 8).isOk = false := by lem_rfl

example : readable hl 8 := by lem_rfl
example : readable il 0 = false := by lem_rfl

run_cmd do
  for n in [``Linked.Certificate.trueTrees, ``pairedTrees, ``definitions, ``idPair] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked.TreeTests

module

import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Consequence
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Checking the definition and its caller with abstract quantification -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback

open Lem
open scoped Lem.Shallow

private def inputs {ss} (_ : Shallow.Parsed ss) := ss

variable (q : (D : Core.TypeModel) → Lem.Standard.Predicates D)

attribute [local irreducible] batch

private def project : Lem.Standard.Linked .hol (inputs Source.files ++ inputs Client.client) :=
  ⟨(batch q).1, files, by
    unfold Elaboration.parseSources inputs
    simp only [List.mapM_append, ← Elaboration.parseSources.eq_1, Source.files.property, Client.client.property]
    rfl, build q⟩

example : Lem.Standard.linkSources .hol _ (some q) = .ok (project q) :=
  Lem.Standard.linkSources_of_files (project q).source.parsed (linked q)

private def wrapper := (wrapper? (project q)).get (by lem_rfl)

example : (Comparator.check (project q) Source.functionType Source.functionKey Client.route.target true false).isNone :=
  by lem_rfl

example : (Comparator.check (project q) Source.functionType Source.functionKey ⟨"min", "="⟩ false false).isNone :=
  by lem_rfl

variable {O : TypeOps} (L : Library O)

private def test := (observation? L (wrapper q) true true (fields true true)).get (by lem_rfl)

example (sep : L.Separated) : (kernelRoom O).Entails (theory L) (test q L).read.native.lower :=
  ((test q L).entails sep).2 ((test q L).result sep)

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback

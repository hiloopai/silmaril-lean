module

public import Silmaril.Computability.Pds.Normalize.Thms

/-!
# The normalization, computed

A valid query whose declarations repeat, so the prepared machine's `states.Nodup` fails on it,
normalized and checked by the kernel.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Normalize.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Normalize

/-- Declarations `inr 0, inl 1, inr 0, inr 2, inl 1`. The obligations are canonical against the
**duplicated** list, so they repeat too. -/
def qd : Query where
  states := [Sum.inr 0, Sum.inl 1, Sum.inr 0, Sum.inr 2, Sum.inl 1]
  letters := [0, 1, 0]
  rules := [⟨1, 0, [⟨1, [1]⟩]⟩]
  edges := [⟨Sum.inl 1, 0, [Sum.inr 0, Sum.inr 0, Sum.inr 2]⟩, ⟨Sum.inl 1, 1, [Sum.inr 2]⟩,
    ⟨Sum.inr 2, 0, []⟩]
  final := [Sum.inr 2, Sum.inr 0]
  queryState := Sum.inl 1
  stack := [0, 1]

example : Checker.valid qd = true := by decide
example : ¬ qd.states.Nodup := by decide

/-- First occurrences, in declaration order. -/
example : (normQuery qd).states = [Sum.inr 0, Sum.inl 1, Sum.inr 2] := by decide

/-- The obligations, re-filtered against the deduplicated declarations: the repeated `inr 0`
is gone, the order is the declarations' own. -/
example : (normQuery qd).edges = [⟨Sum.inl 1, 0, [Sum.inr 0, Sum.inr 2]⟩,
    ⟨Sum.inl 1, 1, [Sum.inr 2]⟩, ⟨Sum.inr 2, 0, []⟩] := by decide

/-- The streaming form: the same as deduplicating each obligation list on its own. -/
example : (qd.edges.map fun e => declDedup e.targets) =
    (normQuery qd).edges.map Edge.targets := by decide

example : Checker.valid (normQuery qd) = true := by decide
example : (normQuery qd).states.Nodup := by decide
example : (normQuery qd).edges.Nodup := by decide

/-- The prepared frame shrinks: 10 symbols fewer here. -/
example : (queryFrame qd.states qd.system qd.automaton qd.letters qd.queryState qd.stack []).length
    = 102 := by decide
example : (queryFrame (normQuery qd).states qd.system (normQuery qd).automaton qd.letters
    qd.queryState qd.stack []).length = 92 := by decide

/-- And the theorem's form, without computation. -/
example : PreparedValid (normQuery qd).states qd.letters qd.system (normQuery qd).automaton
    qd.queryState := preparedValid_normQuery (by decide)

end Silmaril.Computability.Pds.Normalize.Examples

end

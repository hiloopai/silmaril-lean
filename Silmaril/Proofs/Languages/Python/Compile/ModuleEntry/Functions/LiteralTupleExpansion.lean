module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Defs

public section

namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions

open Silmaril.Languages.Python
open Compile.ModuleEntry.Functions (literalTupleExpansion? exactIntActual?)

theorem literalTupleExpansion_spec {arguments flattened : List (Source.ArgumentKind × Source.Expr)}
    (expanded : literalTupleExpansion? arguments = some flattened) :
    ∃ leading items, arguments = leading ++ [(.unpackIterable, .tuple items)] ∧
      flattened = leading ++ items.map (.positional, ·) ∧ flattened.length ≤ 4 ∧
      flattened.all (fun argument => (exactIntActual? argument).isSome) = true := by
  unfold literalTupleExpansion? at expanded
  split at expanded
  next items found =>
    dsimp only at expanded
    split at expanded
    next checked =>
      have ⟨leading, source⟩ := List.getLast?_eq_some_iff.mp found
      subst arguments
      simp only [List.dropLast_append_cons, List.dropLast_singleton, List.append_nil] at expanded checked
      cases expanded
      exact ⟨leading, items, rfl, rfl, of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1,
        (Bool.and_eq_true_iff.mp checked).2⟩
    next => contradiction
  next => contradiction

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions

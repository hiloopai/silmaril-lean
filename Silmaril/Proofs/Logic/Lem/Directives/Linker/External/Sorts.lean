module

public import Silmaril.Logic.Lem.Directives.Linker.External.Sorts

public section
namespace Silmaril.Logic.Lem.Directives.Linker.External.Proofs
open Core Elaboration

variable {t : Surface.Target} {s : Scope} {d : Surface.DeclNode} (a : Sorts t s d) {n : Nat}
  (env : SortEnv) (δ : TyEnv n)

private theorem position (x : Ty n ⊕ Nat) (e : Option (Option String)) :
    a.accepts env δ x e.join ↔ ∀ name, e = some (some name) → a.holds env δ name x := by
  rcases e with _ | (_ | name) <;> simp [Sorts.accepts]

theorem satisfied (ν : Fin a.head.numArity → Nat) (σ : Fin a.head.arity → Ty n) :
    a.satisfied env δ (a.annotate ν σ) ↔ a.requires ν σ env δ := by
  simp only [Sorts.satisfied, Sorts.annotate, Sorts.requires, position]

private theorem at_kind (ks : List Datatype.Source.Kind) (k) (j) :
    j ∈ positions ks k ↔ ks[j]? = some k := by
  simp only [positions, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
  intro h
  exact (List.getElem?_eq_some_iff.mp h).1

private theorem at_index {α} (xs : List α) {n} (h : n = xs.length) (u : α) :
    (∃ i : Fin n, xs.get (i.cast h) = u) ↔ u ∈ xs := by
  cases h
  exact List.mem_iff_get.symm

theorem kind_iff (j : Nat) :
    ((∃ i, a.typeIndex i = j) ↔ a.kinds[j]? = some .ty) ∧
    ((∃ i, a.sizeIndex i = j) ↔ a.kinds[j]? = some .length) := by
  simp only [Sorts.typeIndex, Sorts.sizeIndex, at_index, at_kind, and_self]

end Silmaril.Logic.Lem.Directives.Linker.External.Proofs

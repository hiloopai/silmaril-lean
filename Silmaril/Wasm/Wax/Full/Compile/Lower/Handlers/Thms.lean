module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Handlers.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Handlers

public section

/-! # Handlers lowering: properties

* The `catch` and `on` immediates lose nothing but source locations: reading the lowered
  clause back gives the clause, provided no label is the function's result label (a depth)
  and no type name is remapped. Each catch kind (`catch`, `catch_ref`, `catch_all`,
  `catch_all_ref`) and each handler kind (`on t -> 'l`, `on t -> switch`) is kept.
* The labels a structured `try` introduces (one per arm, and `join`) are pairwise distinct
  and avoid every label they must avoid, so the block ladder captures no branch.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Handlers

theorem readCatch_lowerCatch (st : LState) (h : st.retLabel = none) (c : Catch) :
    readCatch (lowerCatch id (labelOf st) c) = some (eraseCatch c) := by
  cases c <;> simp [lowerCatch, labelOf, h, readCatch, readId, eraseCatch, eraseId, index]

theorem readOn_lowerOn (st : LState) (h : st.retLabel = none) (c : OnClause) :
    readOn (lowerOn id (labelOf st) c) = some (eraseOn c) := by
  cases c <;> simp [lowerOn, labelOf, h, readOn, readId, eraseOn, eraseId, index]

/-- The labels of a structured `try` are fresh. -/
theorem freshTryLabels_fresh {avoid : List String} {n : Nat} {arms : List String}
    {join : String} (h : freshTryLabels avoid n = some (arms, join)) :
    arms.length = n ∧ (join :: arms).Nodup ∧ ∀ x ∈ join :: arms, x ∉ avoid :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Handlers.freshTryLabels_fresh h

end Silmaril.Wasm.Wax.Full.Lower.Handlers

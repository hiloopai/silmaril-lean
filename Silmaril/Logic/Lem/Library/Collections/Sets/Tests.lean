module

import Silmaril.Logic.Lem.Library.Collections.Sets.Thms
meta import Silmaril.Logic.Lem.Library.Collections.Sets.Defs

/-! # Collection contract regressions -/

namespace Silmaril.Logic.Lem.Library.Collections.Sets

#guard [0, 1, 2, 3].map (insert 2 (fromList [3, 1, 1])) == [false, true, true, true]

-- Both traversals are allowed. List construction does not commute.
example : Folds List.cons ({1, 2} : Set Nat) [] [1, 2] :=
  ⟨[1, 2], ⟨by decide, by simp⟩, rfl⟩
example : Folds List.cons ({1, 2} : Set Nat) [] [2, 1] :=
  ⟨[2, 1], ⟨by decide, by simp [or_comm]⟩, rfl⟩

example (m : Map.Table Nat Nat)
    (h : Folds (fun k => Map.insert k (k + 3)) {1, 2} Map.empty m) : m 1 = some 4 :=
  (fromSet_lookup (· + 3) m h 1 4).mpr ⟨by simp, rfl⟩

example : edges (closure ({(1, 2), (2, 3)} : Set (Nat × Nat))) 1 3 :=
  closure_trans _ (y := 2) (closure_contains _ (by simp)) (closure_contains _ (by simp))

example : ¬ edges (closure (∅ : Set (Nat × Nat))) 1 1 :=
  fun h => closure_least ∅ ∅ (fun _ hx => hx) (fun _ _ _ hx _ => hx.elim) h

end Silmaril.Logic.Lem.Library.Collections.Sets

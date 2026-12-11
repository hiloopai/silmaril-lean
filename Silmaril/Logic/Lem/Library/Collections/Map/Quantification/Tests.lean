module

public import Silmaril.Logic.Lem.Library.Collections.Map.Quantification.Thms

/-! # Quantification over the two updates in the pinned Map assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Map

variable {K V : Type} [DecidableEq K] (k l : K) (u v : V)

theorem graph_two (ne : k ≠ l) :
    graph (insert k u (insert l v empty)) = {(k, u), (l, v)} := by
  ext ⟨x,y⟩
  by_cases a : x = k <;> by_cases b : x = l <;>
    simp_all [graph, insert, empty, Function.update_apply, eq_comm]

/-- The two writes in the upstream all and any assertions. -/
def pairMap (a b : Bool) : Table Nat Bool := insert 36 a (insert 16 b empty)

theorem all_two (a b : Bool) (P : Nat → Bool → Prop) :
    allEntries (pairMap a b) P ↔ P 36 a ∧ P 16 b := by
  simp [allEntries, pairMap, graph_two 36 16 a b (by decide)]

theorem any_two (a b : Bool) (P : Nat → Bool → Prop) :
    anyEntry (pairMap a b) P ↔ P 36 a ∨ P 16 b := by
  simp [anyEntry, pairMap, graph_two 36 16 a b (by decide)]

theorem pairMap_finite (a b : Bool) : (domain (pairMap a b)).Finite := by
  simp [pairMap, domain_insert, domain_empty]

open Classical in
/-- The mathematical assertions in their original order. -/
noncomputable def quantificationTests (all any : Table Nat Bool → (Nat → Bool → Prop) → Prop) : List Bool :=
  let yes := fun _ v => v = true
  let no := fun _ v => v = false
  [decide (any (pairMap false true) yes), decide (¬ any (pairMap false false) yes),
   decide (any (pairMap false true) no), decide (¬ any (pairMap true true) no),
   decide (all (pairMap true true) yes), decide (¬ all (pairMap true false) yes),
   decide (all (pairMap false false) no), decide (¬ all (pairMap false true) no)]

theorem entries_test : quantificationTests allEntries anyEntry = List.replicate 8 true := by
  simp [quantificationTests, all_two, any_two, List.replicate]

theorem pairs_test : quantificationTests allPairs anyPair = [true, false, true, false, false, true, false, true] := by
  simp [quantificationTests, not_allPairs, anyPair_holds]

end Silmaril.Logic.Lem.Library.Collections.Map

module

public import tests.ssa.krishnaswami.PoolColoursAdv
public import tests.ssa.krishnaswami.PoolLiberal
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-!
Downstream controls for Neel Krishnaswami's liberal observer.
These are tests on supplied states and labels, independent of reachability.
-/

@[expose] public section

namespace SSA.Std.PoolColoursClient

open Nom SepAlg Pool
open SC.Pool (LbThr stripTok)
open scoped ProdAlg
noncomputable section

attribute [local instance] instSepAlgResource

/-- All three token maps are restricted by key. The heap and unrelated keys survive. -/
theorem tokenControl (g : Resource) :
    let h := stripTok {1} g
    h.1 = g.1 ∧ h.2.1.val 1 = none ∧ h.2.2.1.val 1 = none ∧ h.2.2.2.val 1 = none ∧
      h.2.1.val 2 = g.2.1.val 2 ∧ h.2.2.1.val 2 = g.2.2.1.val 2 ∧ h.2.2.2.val 2 = g.2.2.2.val 2 := by
  simp [stripTok, FMap.without]

/-- A fork cannot be reported as a table-making label by an internal thread. -/
theorem noForkLabel (x y : Observer) (B N : Finset ℕ) :
    ¬ LbThr M sem E x B N (.node (.fork 1 φ)) y := by
  intro h
  have empty : ({1} : Finset ℕ) = ∅ := h.made_eq
  exact Finset.singleton_ne_empty 1 empty

/-- An underlying observer which can take a marked quiet move. -/
def ticking : Pool.Env ℕ (Heap ℕ) (Fml ℕ) PUnit where
  Q := PUnit
  part _ := emp
  move _ B N l acc _ := B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ acc = true

local instance : MulAction (FinPerm ℕ) ticking.Q :=
  inferInstanceAs (MulAction (FinPerm ℕ) PUnit)

/-- The internal mark gate does not apply to moves inherited from the observer. -/
theorem inheritedMark :
    (SC.Pool.Env.liberal M sem ticking (fun _ => False)).move
      (before {1, 2}) ∅ ∅ .quiet true (before {1, 2}) := by
  have fit : FitsAt sem σ emp emp := fitsAt_one (join_emp emp)
  exact .inr ⟨.env ⟨rfl, rfl, rfl, rfl⟩ (fun _ bad => by cases bad) rfl fit.prod, rfl, rfl⟩

end
end SSA.Std.PoolColoursClient

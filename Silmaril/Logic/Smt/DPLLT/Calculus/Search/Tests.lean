module

import Silmaril.Logic.Smt.DPLLT.Calculus.Search.Thms
meta import Silmaril.Logic.Smt.DPLLT.Calculus.Search.Defs
meta import Silmaril.Logic.Smt.DPLLT.Calculus.Defs

namespace Silmaril.Logic.Smt.DPLLT.Calculus.Search.Tests

open Uflia (SortCode)

private inductive Symbol : (n : Nat) → (Fin n → SortCode Empty) → SortCode Empty → Type where
  | x : Symbol 0 Fin.elim0 .int

private def signature : Uflia.Signature Empty := ⟨Symbol⟩

private def x : Uflia.Term signature .int := .app (.uf Symbol.x) (fun i => i.elim0)

private def atoms : AtomMap signature := ⟨#[
  .app .lt (Fin.cases x (fun _ => Uflia.Term.integer 0)),
  .app .le (Fin.cases (Uflia.Term.integer 0) (fun _ => x))]⟩

private def below : Literal atoms := ⟨⟨0, by decide⟩, true⟩
private def above : Literal atoms := ⟨⟨1, by decide⟩, true⟩

private instance : DecidableEq (Literal atoms) := fun ⟨i, p⟩ ⟨j, q⟩ =>
  decidable_of_iff (i = j ∧ p = q) (by simp)

private def atZero : Uflia.Model signature :=
  ⟨Uflia.Carriers.trivial Empty, fun symbol _ => match symbol with | .x => 0⟩

private def bad : Trail atoms := [below, above]
private def good : Trail atoms := [opposite below, above]

private theorem refutation : (Uflia.room signature).Unsatisfiable (trailTheory bad) := by
  rintro ⟨M, hM⟩
  have h := holds_trailTheory.mp hM
  have lt := h below (by simp [bad])
  have le := h above (by simp [bad])
  change decide (M.eval x < (0 : Int)) = true at lt
  change decide ((0 : Int) ≤ M.eval x) = true at le
  exact (Int.not_lt.mpr (of_decide_eq_true le)) (of_decide_eq_true lt)

private theorem model : atZero ∈ (Uflia.room signature).modelsOf (trailTheory good) := by
  apply holds_trailTheory.mpr
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · change !(decide ((0 : Int) < 0)) = true
    decide
  · obtain rfl : l = above := List.mem_singleton.mp hl
    change decide ((0 : Int) ≤ 0) = true
    decide

-- Only the two indicated complete trails can have receipts.
private def oracle (conflict witness : Bool) : TheoryOracle atoms := fun σ =>
  if h : conflict = true ∧ σ = bad then some (.unsat (h.2.symm ▸ refutation))
  else if h : witness = true ∧ σ = good then some (.sat atZero (h.2.symm ▸ model))
  else none

private def verdict {F : Problem atoms} {o : TheoryOracle atoms} :
    Option (CheckedResult o F []) → Option Bool
  | some ⟨.sat _, _⟩ => some true
  | some ⟨.unsat, _⟩ => some false
  | none => none

private def satInput : Problem atoms := [[above]]

-- The positive split closes in theory. The negative split returns a witness.
#guard verdict (solve (oracle true true) satInput) == some true

-- No positive receipt still permits the negative witness.
#guard verdict (solve (oracle false true) satInput) == some true

-- A refutation-only oracle closes the positive split and leaves the other open.
#guard verdict (solve (oracle true false) satInput) == none

-- The unknown first split also cannot combine with a Boolean conflict in its sibling.
#guard verdict (solve (oracle false false) [[below, above], [below, opposite above]]) == none

-- The second unit is forced by the first. The model receipt is order-sensitive.
#guard verdict (solve (oracle false true) [[above, above], [opposite above, opposite below]]) ==
  some true

-- Units can also lead to a total trail refuted by the theory oracle.
#guard verdict (solve (oracle true false) [[above], [below]]) == some false

-- Both decision branches can close by Boolean propagation and conflict alone.
#guard verdict (solve (oracle false false)
  [[below, above], [below, opposite above], [opposite below, above],
    [opposite below, opposite above]]) == some false

#guard verdict (solve (oracle false false) ([[]] : Problem atoms)) == some false

#guard (match (solve (oracle true true) satInput).map toCertificate with
  | some (.sat ..) => true
  | _ => false)

end Silmaril.Logic.Smt.DPLLT.Calculus.Search.Tests

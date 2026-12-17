module

import Silmaril.SSA.KrishnaswamiLiberalJoin.Thms
import Silmaril.SSA.StandardLazyBack.Thms
import all tests.ssa.«lazy-back-start».Examples

/-! Independent examples for Neel Krishnaswami's live marking, invariant
and exact target construction. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V6807f849.Sys.Examples

/-- There is one state and a pool step from that state to itself. -/
def loop : SSA.Sys Unit where
  step _ _ := True
  move _ _ _ := False
  bot _ := False

/-- Reachability agrees, but live infinitude alone cannot give marked infinitude. -/
theorem stepLoop : (live loop).Inf () ∧ ¬ loop.Inf () := by
  constructor
  · exact ⟨fun _ => True, trivial, fun a _ => ⟨a, a, .refl _, .inr ⟨rfl, trivial⟩, trivial⟩⟩
  · rintro ⟨I, start, next⟩
    obtain ⟨_, _, _, impossible, _⟩ := next () start
    exact impossible

end SSA.V6807f849.Sys.Examples

namespace SSA.V6807f849.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open scoped ProdAlg
noncomputable section

abbrev fz (_ : Unit) : Val ℕ := .num 7

private theorem laws : BackHyp M sem E fz owns ∅ := by
  have hn : E.Named ∅ := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
  exact StandardLazyBack.backHyp hn (fun π _ => (Val.smul_num π 7).symm)

abbrev target (bs : List (ℕ × ℕ)) := (bdPerm bs • rest).withTbl source.toTbl

/-- The standard machine laws and old outbox separation are discharged.
Both pool shapes are specified, and the two observer states must differ. -/
theorem twoStandardTargets :
    ∃ o₀ o₁ : liberal.Q,
      LzBackT M sem E fz [] ⟨∅⟩ D source x.shown x D (target []) o₀ ∧
      LzBackT M sem E fz [(1, 2)] ⟨∅⟩ D source x.shown x (D ∪ {2}) (target [(1, 2)]) o₁ ∧
      LibOk E ∅ o₀ ∧ LibOk E ∅ o₁ ∧ o₀ ≠ o₁ := by
  have apart : Disjoint source.pool.dom x.env.pool.out.dom := Finset.disjoint_empty_right _
  obtain ⟨o₀, rel₀, _, free₀, ok₀⟩ := BackStart.target_ok laws entry.1 rfl apart separateLists.1
  obtain ⟨o₁, rel₁, _, free₁, ok₁⟩ := BackStart.target_ok laws entry.1 rfl apart separateLists.2.1
  refine ⟨o₀, o₁, by simpa using rel₀, by simpa using rel₁, ok₀, ok₁, ?_⟩
  intro e
  rw [e, free₁] at free₀
  have h := congrArg (fun s : Finset ℕ => 2 ∈ s) free₀
  simp [old, SSA.SC.Pool.LibSt.start, D] at h

/-- Deliberately forget all known names. The ghost is empty, so the new
invariant persists. The earlier one and knowledge of the state both fail. -/
theorem unsupported :
    BackInvAt M sem E owns ∅ Rs ((∅, source, Sum.inl x), ⟨∅⟩) ∧
    ¬ V292a0645.SC.Pool.BackInvAt M sem E owns ∅ Rs ((∅, source, Sum.inl x), ⟨∅⟩) ∧
    ¬ Known L ∅ source (Sum.inl x) := by
  have hi := BackStart.inv laws entry.1
  have missing : ¬ x.seen ⊆ ∅ := by decide
  refine ⟨?_, fun h => missing h.seenD, fun h => ?_⟩
  · unfold BackInvAt at hi ⊢
    exact { hi with pcD := Finset.empty_subset _ }
  · exact missing (LzSt.seen_subset (fun π hp => Sum.inl.inj (h.state π hp)))

end
end SSA.V6807f849.SC.Pool.Examples

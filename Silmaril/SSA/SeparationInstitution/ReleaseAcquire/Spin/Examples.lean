module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Spin.Thms
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples.Thms

/-! # A private-word implementation and the limit of total correctness -/

public section

namespace Silmaril.SSA.SeparationInstitution.ReleaseAcquire.CAS

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.RAModelBridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Includes arbitrary earlier histories and an arbitrary outside heap.
Only the empty part is needed by the program. -/
theorem protected_program (root : A) (m : Memory A) (hw : m.WF) :
    result .tot root (Spin.encode (startAt root (Std.prog2.den PUnit.unit) m)) m.heap
      (Machine.plus (exitPostT Std.post2)) := by
  refine implement (Examples.protected_total A) (s := ⟨root, m, m.heap⟩) rfl
    ⟨Finset.empty_subset _, hw, join_comm (join_emp _), ?_⟩ (Spin.decode_encode _)
  exact fun x hx => (Finset.notMem_empty x hx).elim

/-- The bridge's three-message example separates unfair spinning from
divergence by advancing turns. An old held bit can be read repeatedly. -/
theorem unfair_poll (root ℓ : A) :
    Spin.Diverges root (Spin.poll root ℓ) ∧ ¬ AdvancingDivergence root (Spin.poll root ℓ) := by
  obtain ⟨_, _, hd, hn⟩ := Spin.poll_diverges root ℓ
  exact ⟨hd, fun h => hn (advancing_iff.mp h)⟩

end Silmaril.SSA.SeparationInstitution.ReleaseAcquire.CAS

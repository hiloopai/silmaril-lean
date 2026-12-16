module

public import Silmaril.SSA.BaseInsertion.Signature.RecordTests.Defs
import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Equation
import Silmaril.Proofs.SSA.BaseInsertion.Signature.RecordTests.Outcomes

/-! Apply the two-claim test at a fixed record in Krishnaswami's calculus. -/

public section

namespace SSA.BaseInsertion.Signature.RecordTests.Proofs

open Nom Ref

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {γ : (model N).env Γ} {x : (model N).lab k} {w : Heap N} {a : N}

theorem visible (h : SoundAt L M γ x w a) : a ∈ supp γ := by
  by_contra hn
  have eq := h _ _ (test_eq L M) (external_type .opaque L.wk M.wk) (external_type .direct L.wk M.wk)
  unfold Matches at eq
  rw [opaque_out γ a hn, direct_out] at eq
  exact Set.singleton_ne_empty _ (Option.some.inj eq).symm

end SSA.BaseInsertion.Signature.RecordTests.Proofs

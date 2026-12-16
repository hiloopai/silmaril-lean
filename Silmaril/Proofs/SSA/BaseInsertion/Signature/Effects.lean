module

public import Silmaril.SSA.BaseInsertion.Signature.Defs

/-! # S13 still applies with the additional instruction -/

public section

namespace SSA.BaseInsertion.Signature.Proofs

open Ref BaseStructure

/-- This algebra has the same context-independent carrier and operations
as the standard one. Only the set of action generators changes. -/
theorem thenLaws (N : Type) [DecidableEq N] [Infinite N] : ThenLaws (effects N) := by
  let h := heap_then N
  let P : Assn (Std.model N) [] := .emp
  exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ a b d => h.seq_assoc P a b d,
    fun _ a b d => h.join_seq_le P a b d,
    fun _ d => h.one_le_seq P d,
    fun e d => h.seq_mono_left (P := P) e d,
    fun e d => h.seq_mono_right (P := P) e d⟩

end SSA.BaseInsertion.Signature.Proofs

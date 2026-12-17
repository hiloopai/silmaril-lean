module

public import Silmaril.SSA.KrishnaswamiSysSeq.Run.SysSeq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSysSeq.Run.SysSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysSeq.lean
   Revision 25ea548207a0332595ca5f20451eb4aef9db2073. See NOTICES/KrishnaswamiSSA. -/

/-!
# An infinite marked run as a sequence

Krishnaswami's refinement note §4.15 (L0) uses a sequence to look ahead in a
single run. A marked move is available at or after every index. The sequence
records states. Several transitions can connect the same two states.
-/

public section

namespace SSA.Sys

variable {St : Type*} {S : Sys St}

/-- A state with a run with infinitely many marked moves is near a marked move. -/
theorem Inf.near {s : St} (h : S.Inf s) : ∃ n, S.Near n s :=
  Proofs.Inf.near h

/-- **A run with infinitely many marked moves, as a sequence.**  From a state with `Inf`: a sequence of
states that starts there, each with a transition to the next, in which a marked move comes after every
place. -/
theorem Inf.exists_seq {s : St} (h : S.Inf s) :
    ∃ f : ℕ → St, f 0 = s ∧ (∀ i, S.tr (f i) (f (i + 1))) ∧
      ∀ i, ∃ j, i ≤ j ∧ S.move (f j) true (f (j + 1)) :=
  Proofs.Inf.exists_seq h

/-- A sequence of states, each with a transition to the next, in which a marked move comes after every
place, gives a run with infinitely many marked moves from each of its states. -/
theorem Inf.of_seq {f : ℕ → St} (htr : ∀ i, S.tr (f i) (f (i + 1)))
    (hm : ∀ i, ∃ j, i ≤ j ∧ S.move (f j) true (f (j + 1))) (i : ℕ) : S.Inf (f i) :=
  Proofs.Inf.of_seq htr hm i

/-- `Inf`, as a sequence. -/
theorem inf_iff_seq {s : St} :
    S.Inf s ↔ ∃ f : ℕ → St, f 0 = s ∧ (∀ i, S.tr (f i) (f (i + 1))) ∧
      ∀ i, ∃ j, i ≤ j ∧ S.move (f j) true (f (j + 1)) :=
  ⟨Inf.exists_seq, fun ⟨_, h0, htr, hm⟩ => h0 ▸ Inf.of_seq htr hm 0⟩

end SSA.Sys

module

public import Silmaril.SSA.LiberalJoinCounterexample.Defs
import Silmaril.Proofs.SSA.LiberalJoinCounterexample.Resources
import Silmaril.Proofs.SSA.LiberalJoinCounterexample.Relation
import Silmaril.Proofs.SSA.LiberalJoinCounterexample.Stop
import Silmaril.Proofs.SSA.LiberalJoinCounterexample.Start

/-! Independent Silmaril proof of Neel Krishnaswami's counterexample to the
unguarded `LibJoinOk` of ssa-v2. The claim concerns a base observer move.
The additional premises of the pool-step case hold here. See
docs/ssa/ssa-v2/liberal-join-counterexample.md and NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.LiberalJoinCounterexample

open Pool Nom SepAlg
open SC.Pool (LibSt stripTok)
open V2e3b0cdc.SC.Pool (LibJoin LibJoinOk)
open scoped Pointwise ProdAlg

attribute [local instance] resourceAlg

/-- For each choice of mark, this particular standard-model observer refutes
the released proposition. No reachability premise occurs in that proposition. -/
theorem not_libJoinOk (mark : Bool) : ¬ LibJoinOk M sem (observer mark) ∅ :=
  Proofs.not_libJoinOk mark

/-! ## Related initial states -/

/-- All permutations act on the observer. It needs no permanent names. -/
theorem named (mark : Bool) : (observer mark).Named ∅ :=
  Proofs.named mark

/-- The initial renaming is the identity. Both pools fit and both states are known. -/
theorem related (mark : Bool) : LibJoin M sem (observer mark) ∅ 1 source target merged :=
  Proofs.related mark

/-- The common support can be chosen inside the source domain and contains
the permanent names. This is the extra support premise of the pool-step case. -/
theorem freeX :
    ∃ s : Finset ℕ, s ⊆ source.1 ∧ ∅ ⊆ s ∧ Supports (↑s : Set ℕ) outside ∧
      Supports (↑s : Set ℕ) before.pool ∧ Supports (↑s : Set ℕ) before.env ∧ Disjoint s before.free :=
  Proofs.freeX

/-- No outside thread or pending result uses a private ID. -/
theorem privIds : Disjoint before.priv (outside.pool.dom ∪ outside.out.dom) :=
  Proofs.privIds

/-- The merged pool fits the base part with this specific whole. -/
theorem fit_merged : FitsAt sem merged (held 0 1) whole :=
  Proofs.fit_merged

/-- The liberal observer displays only the orphan run token before the move. -/
theorem visible (mark : Bool) :
    (liberal mark).part before = token 0 1 ∧ (liberal mark).part after = emp :=
  Proofs.visible mark

/-- The outside pool fits before the move with the orphan run token as its whole. -/
theorem fit_before (mark : Bool) : FitsAt sem outside ((liberal mark).part before) (token 0 1) :=
  Proofs.fit_before mark

/-- After the move the outside pool fits the empty whole. -/
theorem fit_after (mark : Bool) : FitsAt sem outside ((liberal mark).part after) emp :=
  Proofs.fit_after mark

/-! ## The mismatch at a stop -/

/-- An auxiliary table with thread 1 running admits the stop. -/
theorem auxiliary_stop : MvOk sem (held 0 1) (stop 0 1) emp :=
  Proofs.auxiliary_stop

/-- The liberal system can actually take this move with the chosen mark. -/
theorem source_move (mark : Bool) : (sys M sem (liberal mark)).move source mark successor :=
  Proofs.source_move mark

/-- At the real merged table no stop with this payload can leave the base part empty. -/
theorem no_merged_stop {T : Tbl ℕ (Heap ℕ) (Std.Fml ℕ)} :
    ¬ EAct sem merged.toTbl (held 0 1) (.stop 1 (handle 0)) T emp :=
  Proofs.no_merged_stop

/-- No alternative observer move is available, for any mark or successor. -/
theorem no_target_move (mark b : Bool) (w : Finset ℕ × Config × State) :
    ¬ (sys M sem (observer mark)).move target b w :=
  Proofs.no_target_move mark b w

/-- A target pool step keeps the observer state. It cannot give a related
successor at any new renaming, even when the source mark is false. -/
theorem no_matching_step (mark : Bool) {π : FinPerm ℕ} {w : Finset ℕ × Config × State}
    {m : Config} (st : (sys M sem (observer mark)).step target w) :
    ¬ LibJoin M sem (observer mark) ∅ π successor w m :=
  Proofs.no_matching_step mark st

/-! ## Boundaries -/

/-- Key 1 is public and absent from both actual tables, with a run token in the whole. -/
theorem orphaned :
    1 ∉ before.priv ∧ outside.th.val 1 = none ∧ merged.th.val 1 = none ∧
    whole.2.2.2.val 1 = some ⟨orphan 0⟩ :=
  Proofs.orphaned

/-- The standard orphan formula admits the actual stop payload. -/
theorem payload : handle 0 ∈ sem (orphan 0) :=
  Proofs.payload

/-- The orphan formula names private key 0, its payload has a handle there,
and stripping private tokens changes that payload. Both proposed checks fail. -/
theorem hidden_handle :
    0 ∈ before.priv ∧ 0 ∈ supp (𝔸 := ℕ) (orphan 0) ∧ 0 ∈ (handle 0).2.1.dom ∧
    stripTok before.priv (handle 0) ≠ handle 0 :=
  Proofs.hidden_handle

/-- A plain liberal start keeps its inner pool empty. This source needs an
already populated inner pool. No claim is made about entry from a larger stage. -/
theorem unreachable (mark : Bool) (d : Finset ℕ) (σ : Config) (q : State) :
    ¬ (sys M sem (liberal mark)).Reach
      (d, σ, LibSt.start S Unit ((observer mark).part q) q) source :=
  Proofs.unreachable mark d σ q

end SSA.LiberalJoinCounterexample

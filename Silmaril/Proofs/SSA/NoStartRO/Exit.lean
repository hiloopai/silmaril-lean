module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Thms
public import Silmaril.SSA.RunEffectStarts.Pool.Thms
public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Thms
public import Silmaril.Proofs.SSA.NoStartRO.Step

/-! A prefix replacement may change the entire program but preserves
the part, both posts and the level test in the principal-thread induction. -/

public section

universe u
namespace SSA.NoStartRO.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m : WithTop ℕ} {O : Finset ℕ} {Q : PostT A W F X} {Sp : PostP A W F}

theorem hereditary_exit (low : ∀ B, ¬ Below (lvl B) m O) (res : Reserved sem p)
    (total : SC.Pool.TotCl M sem lvl Q Sp D c p m O) :
    ∃ E, D ⊆ E ∧ ((Q O E).Nonempty ∨ (Sp O E).Nonempty) := by
  refine SC.Pool.TotCl.induction (P := fun Q Sp D _ p m O =>
    (∀ B, ¬ Below (lvl B) m O) → Reserved sem p →
      ∃ E, D ⊆ E ∧ ((Q O E).Nonempty ∨ (Sp O E).Nonempty))
    (fun _ _ _ _ _ _ _ _ h => step h) ?_ total low res
  intro Q Sp D c p m O _ below low res
  obtain ⟨_, _, _, _, _, _, _, sub, _, _, _, ih⟩ := below
  obtain ⟨E, le, post⟩ := ih low res
  exact ⟨E, sub.trans le, post⟩

theorem impossible_destroy {b : Part A W F} {a : A} {R : F}
    (whole : Join b (cell W a (LCell.full false R)) p)
    (bad : ∀ x ∈ sem R, ¬ ∃ y, Join b x y) (hc : Supports (↑D : Set A) c) :
    SC.Pool.TotBelow M sem lvl Q D c p m O ∧ SC.Pool.TotCl M sem lvl Q (fun _ _ => ∅) D c p m O := by
  have unfit (E : Finset A) : ¬ Pool.HasStart S X sem E p := by
    intro st
    obtain ⟨_, x, mem, _, fit⟩ := st.free_compatible whole
    obtain ⟨y, j, _⟩ := join_assoc (join_comm whole) fit
    exact bad x mem ⟨y, j⟩
  let E := insert a D
  let w : Tree (thrSigF A F S).R X := Pool.destroyN a ⊥
  have sub : D ⊆ E := Finset.subset_insert ..
  have known : Supports (↑E : Set A) w :=
    Pool.supports_destroyN (Finset.mem_insert_self ..) (fun π _ => Tree.smul_bot π)
  have le : Pool.LeRet M sem E c w p :=
    Pool.LeR.of_not_hasStart (unfit E) (hc.mono sub) known
  have safe (H : SafeRelDT A S W F X) :
      M.SafeDTFRev True sem lvl H Q (fun _ _ => ∅) E w p m O :=
    Machine.safeDTF_destroyRev known whole (fun x mem y j => (bad x mem ⟨y, j⟩).elim)
  refine ⟨⟨E, w, sub, le, Machine.SafeDTotRev.fold (safe _)⟩, ?_⟩
  exact SC.Pool.TotCl.of_le (Pool.ValidRuns.of_not_hasStart (unfit D) hc) sub le
    (SC.Pool.TotCl.step (Pool.ValidRuns.of_not_hasStart (unfit E) known) (safe _))

end SSA.NoStartRO.Proofs

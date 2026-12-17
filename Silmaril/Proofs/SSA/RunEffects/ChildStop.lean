module

public import Silmaril.SSA.KrishnaswamiRunEffects.Stop.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Term.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/-! Silmaril proofs using Neel Krishnaswami’s rules for sequencing on SC runs. -/

public section

namespace SSA.Pool.ChildStopProofs

open Nom
open scoped ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {Post : Finset A → Set (Y × Part A W F)}
  {Sp : Finset A → Set (Part A W F)}

-- The original Tree.stopT_eq is specialized to Type 0.
omit [DecidableEq A] [Infinite A] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A Y] in
private theorem stop_node :
    (Tree.stopT : Tree (thrSigF A F S).R Y) =
      Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF A F S).Act) (fun e : PEmpty => e.elim) :=
  Tree.thrOp_bind (S := S) .stop PUnit.unit (fun e : PEmpty => e.elim)

theorem stop (hv : ValidRuns M sem Post Sp D Tree.stopT p) :
    NbR M sem Sp D (Tree.stopT : Tree (thrSigF A F S).R Y) p := by
  rw [stop_node] at hv ⊢
  exact RunEffects.Reserved.nb_stop hv

theorem valid_stop (mem : ∀ K, D ⊆ K → p ∈ Sp K) :
    ValidRuns M sem Post Sp D Tree.stopT p := by
  -- Use the monotone portion of the stop post, then weaken it.
  let stable (K : Finset A) := {r | ∀ L, K ⊆ L → r ∈ Sp L}
  have mono : Monotone stable := fun _ _ sub _ hr L hL => hr L (sub.trans hL)
  have sup : Supports (↑D : Set A) (Tree.stopT : Tree (thrSigF A F S).R Y) :=
    fun π _ => Tree.smul_stopT π
  have hv : ValidRuns M sem Post stable D Tree.stopT p := by
    rw [stop_node] at sup ⊢
    exact ValidRuns.stop mono sup mem
  exact hv.conseq (fun _ => Set.Subset.rfl) (fun K _ hr => hr K (Finset.Subset.refl K))

end SSA.Pool.ChildStopProofs

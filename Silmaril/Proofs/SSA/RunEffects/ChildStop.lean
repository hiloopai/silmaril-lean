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

variable {c : Tree (thrSigF A F S).R X} {Mid : Finset A → Set (X × Part A W F)}
  {Sp₀ : Finset A → Set (Part A W F)}
  (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent) (hsem : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))

include hW hM hE hI hsem

theorem bind_stop (hc : ValidRuns M sem Mid Sp₀ D c p) (hn : NbR M sem Sp₀ D c p)
    (hSp : ∀ K, Sp₀ K ⊆ Sp K)
    (next : ∀ K x r, D ⊆ K → Supports (↑K : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
      (x, r) ∈ Mid K → ∀ L, K ⊆ L → r ∈ Sp L) :
    ValidRuns M sem Post Sp D (c.bind fun _ => Tree.stopT) p ∧
      NbR M sem Sp D (c.bind fun _ => (Tree.stopT : Tree (thrSigF A F S).R Y)) p := by
  let d : X → Tree (thrSigF A F S).R Y := fun _ => Tree.stopT
  have hd : FunSupports (↑D : Set A) d := fun π _ _ => Tree.smul_stopT π
  have first := hc.conseq (fun _ => Set.Subset.rfl) hSp
  have tail : ∀ K x r, D ⊆ K → Supports (↑K : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
      (x, r) ∈ Mid K → ValidRuns M sem Post Sp K (d x) r :=
    fun K x r sub sup mem => valid_stop (next K x r sub sup mem)
  have hv := ValidRuns.bind hW hM hE hI hsem hd (Finset.Subset.refl D) first tail
  refine ⟨hv, NbR.bind hW hM hE hI hsem hd (Finset.Subset.refl D) first (hn.stop_mono hSp)
    (fun K x r sub sup mem => stop (tail K x r sub sup mem)) ?_⟩
  exact hv.conseq (fun _ => Set.subset_univ _) (fun _ => Set.Subset.rfl)

end SSA.Pool.ChildStopProofs

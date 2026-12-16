module

public import Silmaril.SSA.Refinement.Outbox.Thms
public import Silmaril.SSA.Refinement.LocalOutcomes.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, decision 67 of
`notes/lab-assertions-fork.md` at `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
New Silmaril interpretation of `notes/concurrent/invariant-safety.md` §1.1
on the released SC pool. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

universe u

namespace SSA.Refinement.RunValidity

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

abbrev State (S : ActSig.{u}) (E : Pool.Env A W F X) := Finset A × Pool.Cfg A S W F X × E.Q

/-- The scheduler actually selects thread t while its root is stop.
This retains the step index erased by `sys.step`. -/
inductive StopStep (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (t : A) (r : Part A W F) : State S E → State S E → Prop
  | mk {D σ σ' q z B N κ} :
      σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r) →
      FitsAt sem σ (E.part q) z → Step M sem σ (E.part q) t B N σ' → Disjoint B (D ∪ supp z.1) →
      StopStep M sem E t r (D, σ, q) (D ∪ N ∪ supp z.1, σ', q)

/-- Partial validity (R). Return membership is tested in each outbox.
Stop membership is tested after the actual step and every finite suffix,
even if a later join removes the deposit. There is no progress clause. -/
structure ValidRuns (M : Machine A S W) (sem : F → Set (Part A W F))
    (Post : Finset A → Set (X × Part A W F)) (Sp : Finset A → Set (Part A W F))
    (s : Finset A) (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop where
  supports : Supports (↑s : Set A) c
  returns : Outbox.Returns M sem Post Sp s c p
  prefixes : ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
    s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    ∀ v, (sys M sem E).Reach (D, Cfg.one T t c p o, q) v →
    ¬ LocalOutcomes.LocalFault M sem v.1 v.2.1 ∧
      ∀ r y z, StopStep M sem E t r v y → (sys M sem E).Reach y z → r ∈ Sp z.1

end SSA.Refinement.RunValidity

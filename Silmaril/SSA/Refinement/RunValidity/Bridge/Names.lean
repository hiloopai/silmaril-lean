module

public import Silmaril.SSA.Refinement.RunValidity.Bridge.Defs
import Silmaril.Proofs.SSA.Refinement.RunValidity.Bridge.Names

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decision 67.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.RunValidity.Bridge

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

/-- The new moves are equivariant, label no resources and require no permanent names. -/
theorem named [MulAction (FinPerm A) E.Q] (he : E.Named D) : (extend E).Named D :=
  Proofs.named he

theorem start [MulAction (FinPerm A) E.Q] (he : Start E D T t p o q) :
    Start (extend E) D T t p o q :=
  Proofs.start he

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Replay a prefix with the same pool, observer states and knowledge. -/
theorem lift {u v : State S E} (hr : (sys M sem E).Reach u v) :
    (sys M sem (extend E)).Reach u v :=
  Proofs.lift hr

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Learn exactly the additional names needed to reach L. A move always
learns the support of the current whole heap. -/
theorem enlarge {σ : Cfg A S W F X} {K L : Finset A} {z : Part A W F}
    (hz : FitsAt sem σ (E.part q) z) (hk : K ⊆ L) (hw : supp z.1 ⊆ L) :
    (sys M sem (extend E)).move (K, σ, q) false (L, σ, q) :=
  Proofs.enlarge hz hk hw

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Stopping itself need not grow the index when the whole heap is known. -/
theorem stop_same {σ : Cfg A S W F X} {K : Finset A} {z : Part A W F}
    (hz : FitsAt sem σ (E.part q) z) (hw : supp z.1 ⊆ K)
    (hn : ¬ LocalOutcomes.LocalFault M sem K σ)
    {κ} (ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r)) :
    ∃ τ, StopStep M sem E t r (K, σ, q) (K, τ, q) :=
  Proofs.stop_same hz hw hn ht

/-- With W1 the historical and all-larger-knowledge tests agree for
arbitrary indexed posts. Quantification over all named peers is essential
to this proof. -/
theorem event_iff_outbox (hw : NomSepAlg.W1 A W) :
    RunValidity.ValidRuns M sem Post Sp s c p ↔ Outbox.Valid M sem Post Sp s c p :=
  ⟨Proofs.outbox_of_event hw, of_outbox⟩

end SSA.Refinement.RunValidity.Bridge

module

import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolTight.Thms
import Silmaril.SSA.PoolTight.Thms

/-! Compare Neel Krishnaswami’s tight observer with the independent
Silmaril proof of his earlier proposal. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vc314fd3e.SC.Pool.Clients

open _root_.SSA.Pool Nom
open SSA.V6807f849.Sys (live)
open scoped ProdAlg

universe u

variable {𝔸 W Fml X : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml X} {G : Finset 𝔸}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- The observers agree definitionally, down to their move predicates. -/
theorem sameObserver : Env.tight E = E.tightened := rfl

variable [MulAction (FinPerm 𝔸) E.Q]

/-- The independent reverse simulation also tracks the renamed reservation. -/
theorem forgetReservation {v w : Tight.State S E}
    (rel : Tight.Related (E := E) G v w) : TightRel E G v w := by
  obtain ⟨k, sub, π, fix, _, eq⟩ := rel
  exact ⟨sub, k, π, fix, eq.symm⟩

/-- At the level of relations, the extra inclusion can fail.
This comparison makes no reachability assertion about the empty reservation. -/
theorem smallerReservation {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (kn : Known E G σ q) (ne : G.Nonempty) :
    TightRel E G (G, σ, q) (∅, σ, q) ∧ ¬ Tight.Related (E := E) G (G, σ, q) (∅, σ, q) := by
  refine ⟨tightRel_start kn, ?_⟩
  rintro ⟨_, _, π, _, sub, _⟩
  obtain ⟨a, ha⟩ := ne
  exact Finset.notMem_empty (π a) (sub (Finset.mem_map.mpr ⟨a, ha, rfl⟩))

/-- Apply the author's live lifting to the independent forward simulation,
and his reverse transfer from the same known state. -/
theorem liveBothWays (w1 : NomSepAlg.W1 𝔸 W) (eqv : M.Equivariant)
    (sat : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (kn : Known E G σ q) :
    (live (sys M sem E.tightened)).Inf (G, σ, q) ↔ (live (sys M sem E)).Inf (G, σ, q) := by
  refine ⟨tight_live_inf w1 eqv sat kn, ?_⟩
  have sim := Tight.project (M := M) (sem := sem) kn.env.known
  exact (SSA.Vc314fd3e.Sys.Sim.live sim).inf ⟨subset_rfl, rfl⟩

end SSA.Vc314fd3e.SC.Pool.Clients

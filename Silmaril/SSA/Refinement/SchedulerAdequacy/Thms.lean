module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.Prefixes
public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Closed

/-! P5 and P6 from reachable returns in **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/refinement.md` §§4.6, 4.11–4.12. See the
[scheduler guide](../../../../docs/ssa/ssa-v2/comparisons/scheduler-adequacy.md).
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.SchedulerAdequacy

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

open ClosedOutcomes

variable {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {s : Finset 𝔸}
  {c d : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {h f : W}

/-- Construct the indexed correspondence from stationary fault and outbox tests.
The main thread has no run token. The initial whole must fit and its run ids must be known. -/
theorem of_prefixes (hc : Supports (↑D : Set 𝔸) c) (ht : t₀ ∈ D) (hτ : τ.2.2.dom ⊆ D)
    (fit : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hv : ∀ B K ρ, RunG M sem g D (Cfg.closed t₀ c k) B K ρ →
      ¬ LFault M sem K ρ ∧ ∀ i x p, ρ.out.val i = some (x, p) → i = t₀ ∧ (x, p) ∈ Post K) :
    Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) :=
  Proofs.of_prefixes hc ht hτ fit hv

/-- The source run triple initializes the indexed simulation without W1. -/
theorem of_validRuns (hv : Pool.ValidRuns M sem Post (fun _ => ∅) s c k) (hs : s ⊆ D)
    (start : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (fit : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) :
    Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) :=
  Proofs.of_validRuns hv hs start fit

/-- On the no-fault domain it suffices to check the returning identifiers in this frame. -/
theorem of_domain (hv : NoFault.Domain M sem (fun _ => ∅) s c k) (hs : s ⊆ D)
    (start : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (fit : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) (only : PrincipalAt M sem t₀ g D c k) :
    Related M sem (fun _ => Set.univ) t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) :=
  Proofs.of_domain hv hs start fit only

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- The restriction on returning identifiers transfers by finite refinement alone. -/
theorem principal_down (le : ShowsFinS M sem (fun _ => ∅) s c d k) (hs : s ⊆ D)
    (start : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (fit : Fits sem (Cfg.closed t₀ c k) g) (hr : PrincipalAt M sem t₀ g D d k) :
    PrincipalAt M sem t₀ g D c k :=
  Proofs.principal_down le hs start fit hr

/-- P6 at a named closed start. Without I0, this empty-action implication
is necessary and sufficient for inclusion. Only the upper tree needs the return restriction. -/
theorem inclusion_iff (eqv : M.Equivariant) (ni : M.NoInvent)
    (le : NoFault.LeS M sem (fun _ => ∅) s c d k) (hs : s ⊆ D)
    (start : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (fit : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) (hr : PrincipalAt M sem t₀ g D d k) :
    .fault ∉ observed M c w ∧ .fault ∉ observed M d w ∧
      (observed M c w ⊆ observed M d w ↔
        (ReachesEmpty M sem g D (Cfg.closed t₀ c k) →
          StuckAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ d k) .unit .unit ∨
            ReachesEmpty M sem g D (Cfg.closed t₀ d k))) :=
  Proofs.inclusion_iff eqv ni le hs start fit hr

/-- P6 with I0 beside any compatible frame. Neither W1 nor a stop post on all runs is required. -/
theorem inclusion (eqv : M.Equivariant) (ni : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (le : NoFault.LeS M sem (fun _ => ∅) s c d (h, emp))
    (hr : Outbox.Returns M sem (fun _ => Set.univ) (fun _ => ∅) s d (h, emp)) (hj : Join h f w) :
    .fault ∉ observed M c w ∧ .fault ∉ observed M d w ∧ observed M c w ⊆ observed M d w :=
  Proofs.inclusion eqv ni h0 le hr hj

/-- A path property of the upper tree suffices. In particular, it holds for region denotations. -/
theorem inclusion_of_childStops (eqv : M.Equivariant) (ni : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (le : NoFault.LeS M sem (fun _ => ∅) s c d (h, emp)) (hc : Tree.ChildStops d) (hj : Join h f w) :
    .fault ∉ observed M c w ∧ .fault ∉ observed M d w ∧ observed M c w ⊆ observed M d w :=
  inclusion eqv ni h0 le (childStops_returns hc) hj

/-- Equality needs the structural restriction on just one representative. -/
theorem equality_of_childStops (eqv : M.Equivariant) (ni : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (he : NoFault.EquivS M sem (fun _ => ∅) s c d (h, emp)) (hc : Tree.ChildStops d) (hj : Join h f w) :
    .fault ∉ observed M c w ∧ observed M c w = observed M d w := by
  obtain ⟨nf, _, sub⟩ := inclusion_of_childStops eqv ni h0 he.1 hc hj
  have left := Outbox.constant he.1.shows.finRev (childStops_returns hc)
  exact ⟨nf, Set.Subset.antisymm sub (inclusion eqv ni h0 he.2 left hj).2.2⟩

end SSA.Refinement.SchedulerAdequacy

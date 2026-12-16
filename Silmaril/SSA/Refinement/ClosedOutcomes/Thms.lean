module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Blocking
public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
public import Silmaril.SSA.Refinement.StopTransfer.Thms
import Silmaril.Proofs.SSA.Refinement.ClosedOutcomes.Comparison

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.12
at `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his SC `Thread/PoolClosed3–6` simulation to validity on runs.
-/

public section

namespace SSA.Refinement.ClosedOutcomes

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

variable {s : Finset 𝔸} {c d : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
  {h f : W} {τ : Tok 𝔸 Fml}

/-- The exact remaining obligation at a still observer. Neither global I0 nor
coverage nor infinite marked interaction is required here. -/
theorem subset_iff (hE : M.Equivariant) (hI : M.NoInvent) (hw : supp w ⊆ D)
    {Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hr : Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k))
    (hr' : Related M sem Post' t₀ g D (St.init (Tree.forget d)) w (Cfg.closed t₀ d k))
    (he : ∀ ρ, Ends M sem (Pool.Env.still X g) D (Cfg.closed t₀ c k) .unit ρ .unit →
      Ends M sem (Pool.Env.still X g) D (Cfg.closed t₀ d k) .unit ρ .unit)
    (hd : DivAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ c k) .unit .unit →
      DivAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ d k) .unit .unit)
    (hs : StuckAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ c k) .unit .unit →
      StuckAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ d k) .unit .unit) :
    observed M c w ⊆ observed M d w ↔
      (ReachesEmpty M sem g D (Cfg.closed t₀ c k) →
        StuckAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ d k) .unit .unit ∨
          ReachesEmpty M sem g D (Cfg.closed t₀ d k)) :=
  Proofs.subset_iff hE hI hw hr hr' he hd hs

/-- P6 for the five observations on the no-fault domain. Only the upper
tree needs a separate validity proof. Both sides exclude faults in every frame. -/
theorem outcomes_subset (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (h0 : ∀ a w, M.step a w ≠ some ∅) (hle : NoFault.LeS M sem (fun _ => ∅) s c d (h, emp))
    (hv : ValidRuns M sem Post (fun _ => ∅) s d (h, emp)) (hj : Join h f w) :
    .fault ∉ observed M c w ∧ .fault ∉ observed M d w ∧ observed M c w ⊆ observed M d w :=
  Proofs.outcomes_subset hE hI hW h0 hle hv hj

/-- P6 for mutual refinement. Run validity on one side suffices. -/
theorem outcomes_eq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (h0 : ∀ a w, M.step a w ≠ some ∅) (heq : NoFault.EquivS M sem (fun _ => ∅) s c d (h, emp))
    (hv : ValidRuns M sem Post (fun _ => ∅) s d (h, emp)) (hj : Join h f w) :
    .fault ∉ observed M c w ∧ observed M c w = observed M d w :=
  Proofs.outcomes_eq hE hI hW h0 heq hv hj

/-- The five observations with the original safety premise of §4.6. -/
theorem of_safe_order (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hle : Observations.Order M sem {Observations.dead} (fun _ => ∅) s c d (h, emp)) (hj : Join h f w) :
    .fault ∉ observed M c w ∧ .fault ∉ observed M d w ∧ observed M c w ⊆ observed M d w :=
  outcomes_subset hE hI hW h0 (NoFault.of_observations hle)
    (Machine.SafeDRev.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hle.base.safe') hj

end SSA.Refinement.ClosedOutcomes

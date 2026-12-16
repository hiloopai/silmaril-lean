module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.Defs
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Names
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Prefixes

/-! Initial correspondence for Neel Krishnaswami’s SC pools at a valid closed start.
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

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

/-- A pool step learns enough names to support every successor tree, without W1. -/
theorem TreeNames.step {t : 𝔸} {B N : Finset 𝔸} (hs : TreeNames D σ) (st : Step M sem σ g t B N σ') :
    TreeNames (D ∪ N) σ' :=
  Proofs.treeNames_step hs st

/-- Restrict the source validity test to the stationary environment and the empty table. -/
theorem validPrefixes (hv : Pool.ValidRuns M sem Q (fun _ => ∅) D c k)
    (ht : t₀ ∈ D) (hk : supp k ⊆ D) (hg : supp g ⊆ D) (hf : Fits sem (Cfg.closed t₀ c k) g) :
    ValidPrefixes M sem t₀ g D (Cfg.closed t₀ c k) :=
  Proofs.validPrefixes hv ht hk hg hf

/-- Initialize the correspondence from the two reachable prefix clauses. -/
theorem Match.init (hs : Supports (↑D : Set 𝔸) c) (hv : ValidPrefixes M sem t₀ g D (Cfg.closed t₀ c k))
    (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    Match M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) :=
  Proofs.init hs hv hF hτ ht₀

/-- A live return must belong to the principal, by taking one more step. -/
theorem Match.principal (hR : Match M sem t₀ g D σs w σ) {t : 𝔸} {x : X}
    (ht : σ.pool.val t = some (Tree.ret x, k)) : t = t₀ :=
  Proofs.principal hR ht

/-- All name conditions for initialization follow from a named closed start. -/
theorem of_validRuns (hv : Pool.ValidRuns M sem Q (fun _ => ∅) D c k)
    (ht : t₀ ∈ D) (hk : supp k ⊆ D) (hg : supp g ⊆ D) (hf : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) :
    Match M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) :=
  Match.init hv.sup (validPrefixes hv ht hk hg ⟨_, hf⟩) hf (runs_whole_closed hv.sup hf ht hg hk) ht

end SSA.Refinement.SchedulerAdequacy

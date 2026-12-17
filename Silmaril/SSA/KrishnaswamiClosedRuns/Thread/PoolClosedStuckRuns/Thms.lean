module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolClosedStuck.Thms
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Thread.PoolClosedStuckRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosedStuckRuns.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-- When no thread is enabled, remove residual ended threads until there is no pool step. -/
theorem RelRuns.settle (hR : RelRuns M sem t₀ g D σs w σ) (hno : ∀ i, ¬ σs.Enabled i) :
    ∃ D' σ', RunG M sem g D σ ∅ D' σ' ∧ RelRuns M sem t₀ g D' σs w σ' ∧
      ∀ B D'' σ'', ¬ GStep M sem g D' σ' B D'' σ'' :=
  RelRuns.proof_settle hR hno

/-- Every finite fixed-frame run reaches a related scheduler pool state. -/
theorem RelRuns.run_reaches {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), RelRuns M sem t₀ g D σs w σ →
      ∃ σs' w', RelRuns M sem t₀ g D' σs' w' σ' ∧ M.PoolReaches σs w σs' w' :=
  RelRuns.proof_run_reaches hrun

/-- A pool with no step and no bottom thread has no enabled scheduler thread if base actions
cannot block. -/
theorem RelRuns.not_enabled (hnb : ∀ a w, M.step a w ≠ some ∅) (hR : RelRuns M sem t₀ g D σs w σ)
    (hbot : ¬ σ.AtBot)
    (hno : ∀ B D' σ', ¬ GStep M sem g D σ B D' σ') (i : Thr 𝔸) : ¬ σs.Enabled i :=
  RelRuns.proof_not_enabled hnb hR hbot hno i

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}

/-- Transfer a reachable scheduler block to idle-frame stuckness at a related start. -/
theorem stuckAt_of_blocked_closed_of_rel (hE : M.Equivariant) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none))
    (ht₀ : t₀ ∈ D) (hb : M.withSched.Blocked (run (St.init (Tree.forget c))) w) :
    StuckAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
      PUnit.unit PUnit.unit :=
  proof_stuckAt_of_blocked_closed_of_rel hE hnb hR ht₀ hb

/-- Transfer idle-frame stuckness to a reachable scheduler block at a related start. -/
theorem blocked_of_stuckAt_closed_of_rel (hE : M.Equivariant) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none))
    (hst : StuckAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
      PUnit.unit PUnit.unit) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w :=
  proof_blocked_of_stuckAt_closed_of_rel hE hnb hR hst

/-- Under local validity, a reachable scheduler block implies idle-frame stuckness. -/
theorem stuckAt_of_blocked_closed_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hnb : ∀ a w, M.step a w ≠ some ∅) (hs : ValidRuns M sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hb : M.withSched.Blocked (run (St.init (Tree.forget c))) w) :
    StuckAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
      PUnit.unit PUnit.unit :=
  stuckAt_of_blocked_closed_of_rel hE hnb (hs.relRuns_closed hW hF hτ ht₀ hg hk) ht₀ hb

/-- Under local validity, idle-frame stuckness implies a reachable scheduler block. -/
theorem blocked_of_stuckAt_closed_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hnb : ∀ a w, M.step a w ≠ some ∅) (hs : ValidRuns M sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hst : StuckAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
      PUnit.unit PUnit.unit) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w :=
  blocked_of_stuckAt_closed_of_rel hE hnb (hs.relRuns_closed hW hF hτ ht₀ hg hk) hst

/-- With no blocking base action, closed scheduler blocking is exactly idle-frame stuckness. -/
theorem blocked_closed_iff_stuckAt_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hnb : ∀ a w, M.step a w ≠ some ∅) (hs : ValidRuns M sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
      StuckAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
        PUnit.unit PUnit.unit :=
  ⟨stuckAt_of_blocked_closed_runs hW hE hnb hs hF hτ ht₀ hg hk,
    blocked_of_stuckAt_closed_runs hW hE hnb hs hF hτ ht₀ hg hk⟩

end SC.Pool

end SSA

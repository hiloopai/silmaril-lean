module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed4.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed5.Thms
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed5

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosed5.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-- The initial scheduler and singleton named pool have corresponding tables and trees. -/
theorem _root_.SSA.Pool.Corr.init {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hsup : Supports (↑D : Set 𝔸) (Tree.forget c)) (ht₀ : t₀ ∈ D) :
    Corr t₀ D (St.init (Tree.forget c) : St 𝔸 S X) (Cfg.closed t₀ c k) :=
  SSA.Pool.Corr.proof_init hsup ht₀

/-- Initialize the relation from state validity, a fitting product and known run-token names. -/
theorem RelRuns.init {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hv : Valid M sem (SSA.Pool.Env.still X g) (fun _ => Set.univ) (fun _ => Set.univ) t₀
      (D, Cfg.closed t₀ c k, PUnit.unit))
    (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    RelRuns M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) :=
  RelRuns.proof_init hv hF hτ ht₀

/-- Rule out every immediate scheduler pool fault at a related state. -/
theorem RelRuns.not_poolFault (hR : RelRuns M sem t₀ g D σs w σ) : ¬ M.PoolFault σs w :=
  RelRuns.proof_not_poolFault hR

/-- Along a finite pool run, recover a related scheduler endpoint and preserve completed exits. -/
theorem RelRuns.run_back {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), RelRuns M sem t₀ g D σs w σ →
      ∃ σs' w', RelRuns M sem t₀ g D' σs' w' σ' ∧ ∀ x, σs'.Done x → M.PoolExits σs w B x w' :=
  RelRuns.proof_run_back hrun

/-- A diverging scheduler induces a diverging fixed-frame pool run. -/
theorem RelRuns.divG (hE : M.Equivariant) (hR : RelRuns M sem t₀ g D σs w σ)
    (hdiv : M.withSched.Diverges (run σs) w) : DivG M sem g D σ :=
  RelRuns.proof_divG hE hR hdiv

/-- Convert pool divergence to scheduler pool divergence by bounding consecutive silent removals. -/
theorem RelRuns.poolDiverges (hR : RelRuns M sem t₀ g D σs w σ) (hdiv : DivG M sem g D σ) :
    M.PoolDiverges σs w :=
  RelRuns.proof_poolDiverges hR hdiv

/-- Initialize the threadwise relation using the shared initial correspondence. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.Rel.init {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    RelRev M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) :=
  SSA.ClosedRuns.SC.Pool.Rel.proof_init hs hF hτ ht₀

/-- Lift the finite backward simulation to the threadwise relation. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.Rel.run_back {B : Finset 𝔸}
    (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), RelRev M sem t₀ g D σs w σ →
      ∃ σs' w', RelRev M sem t₀ g D' σs' w' σ' ∧ ∀ x, σs'.Done x → M.PoolExits σs w B x w' :=
  SSA.ClosedRuns.SC.Pool.Rel.proof_run_back hrun

/-- Scheduler divergence yields fixed-frame divergence under threadwise safety. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.Rel.divG (hE : M.Equivariant)
    (hR : RelRev M sem t₀ g D σs w σ)
    (hdiv : M.withSched.Diverges (run σs) w) : DivG M sem g D σ :=
  hR.toRuns.divG hE hdiv

/-- Fixed-frame divergence yields scheduler pool divergence under threadwise safety. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.Rel.poolDiverges (hR : RelRev M sem t₀ g D σs w σ)
    (hdiv : DivG M sem g D σ) :
    M.PoolDiverges σs w :=
  hR.toRuns.poolDiverges hdiv

/-- Characterize a closed exit using a finite fixed-frame run and its made names. -/
theorem exitsTo_closed_iff_of_rel (hE : M.Equivariant)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k))
    {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (B D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W)
        (τ' : Tok 𝔸 Fml), RunG M sem g D (Cfg.closed t₀ c k) B D' σ' ∧ σ'.pool.dom = ∅ ∧
          σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧ o = Res.mk B (x, w') :=
  proof_exitsTo_closed_iff_of_rel hE hR

/-- Closed scheduler divergence agrees with fixed-frame divergence at a related start. -/
theorem diverges_closed_iff_of_rel (hE : M.Equivariant)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k)) :
    M.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
      DivG M sem g D (Cfg.closed t₀ c k) :=
  ⟨fun h => hR.divG hE h, fun h => Machine.diverges_of_poolDiverges hE (hR.poolDiverges h)⟩

/-- No fault is reachable from a related closed start. -/
theorem not_faults_closed_of_rel (hE : M.Equivariant)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k)) :
    ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w :=
  proof_not_faults_closed_of_rel hE hR

/-- Specialize the finite-run exit characterization to a threadwise safe main. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.exitsTo_closed_iff (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o ↔
      ∃ (B D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W)
        (τ' : Tok 𝔸 Fml), RunG M sem g D (Cfg.closed t₀ c k) B D' σ' ∧ σ'.pool.dom = ∅ ∧
          σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧ o = Res.mk B (x, w') :=
  exitsTo_closed_iff_of_rel hE (ClosedRuns.SC.Pool.Rel.init (M := M) hs hF hτ ht₀).toRuns

/-- Specialize the divergence characterization to a threadwise safe main. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.diverges_closed_iff (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hF : FitsAt sem (Cfg.closed t₀ c k) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    M.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
      DivG M sem g D (Cfg.closed t₀ c k) :=
  diverges_closed_iff_of_rel hE (ClosedRuns.SC.Pool.Rel.init (M := M) hs hF hτ ht₀).toRuns

end SC.Pool

end SSA

namespace SSA.SC.Pool.Corr
export _root_.SSA.Pool.Corr (init)
end SSA.SC.Pool.Corr

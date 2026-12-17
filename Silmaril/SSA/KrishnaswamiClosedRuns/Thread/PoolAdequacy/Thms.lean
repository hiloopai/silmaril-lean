module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosedStuckRuns.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdequacy.lean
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
  {D : Finset 𝔸} {w : W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

/-- Inclusion of finite pool observations transports nominal exits between related starts. -/
theorem _root_.SSA.Pool.ShowsFinS.exitsTo_closed_of_rel (hE : M.Equivariant) (hI : M.NoInvent)
    {s : Finset 𝔸} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hR : RelRuns M sem t₀ g D (St.init (Tree.forget c)) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none))
    (hR' : RelRuns M sem t₀ g D (St.init (Tree.forget c')) w
      (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c' k none))
    (hsh : ShowsFinS M sem (fun _ => ∅) s c c' k) (hsD : s ⊆ D)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o :=
  SSA.Pool.ShowsFinS.proof_exitsTo_closed_of_rel hE hI hR hR' hsh hsD hF ht₀ hg hk ho

/-- Transport a closed exit between threadwise safe programs. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.ShowsFinS.exitsTo_closed (hE : M.Equivariant)
    (hI : M.NoInvent)
    {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {s : Finset 𝔸} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k) (hs' : M.SafeDRev sem Q' (fun _ => ∅) D c' k)
    (hsh : ShowsFinS M sem (fun _ => ∅) s c c' k) (hsD : s ⊆ D)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o :=
  SSA.ClosedRuns.SC.Pool.ShowsFinS.proof_exitsTo_closed hE hI hs hs' hsh hsD hF ht₀ hg hk ho

/-- Transport a closed exit between two locally valid programs with a common part and frame. -/
theorem _root_.SSA.Pool.ShowsFinS.exitsTo_closed_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {s : Finset 𝔸} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c k) (hs' : ValidRuns M sem Q' (fun _ => ∅) D c' k)
    (hsh : ShowsFinS M sem (fun _ => ∅) s c c' k) (hsD : s ⊆ D)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o :=
  SSA.Pool.ShowsFinS.proof_exitsTo_closed_runs hW hE hI hs hs' hsh hsD hF ht₀ hg hk ho

/-- A locally valid main with supported world and empty tokens has no reachable fault beside any
joining world frame. -/
theorem validRuns_not_faults (hW1 : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {h g₀ : W}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hj : Join h g₀ w) : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w :=
  proof_validRuns_not_faults hW1 hE hs hh hj

/-- Deduce framed scheduler safety from threadwise safety via validity on runs. -/
theorem _root_.SSA.ClosedRuns.SC.Pool.safeD_not_faults [Nonempty Fml] (hE : M.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {h g₀ : W} (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hj : Join h g₀ w) : ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  exact validRuns_not_faults hW1 hE
    (Machine.SafeDRev.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hs) hh hj

end SC.Pool

end SSA

namespace SSA.SC.Pool.ShowsFinS
export _root_.SSA.Pool.ShowsFinS (exitsTo_closed_of_rel exitsTo_closed_runs)
end SSA.SC.Pool.ShowsFinS

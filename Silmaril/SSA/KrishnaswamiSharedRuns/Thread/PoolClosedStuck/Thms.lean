module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosedStuckRuns.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/PoolClosedStuck.lean,
   revision 014e1d3abdbd796da37553646f2c993516745ff8.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-shared-runs.md. -/

public section

universe u

namespace SSA.V014e1d3a.SC.Pool

open Nom SepAlg _root_.SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {w : W} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}

/-- Silmaril's (P5) corollary. Krishnaswami reduces both directions to
the relation on runs. His proof works without a separate no-fault premise
for the scheduler and without requiring support of the frame in `D`. -/
theorem blocked_closed_iff_stuckAt_of_safeD (hE : M.Equivariant) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
      StuckAt M sem (SSA.Pool.Env.still X g) D (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none)
        PUnit.unit PUnit.unit :=
  let h := (ClosedRuns.SC.Pool.Rel.init (M := M) hs hF hτ ht₀).toRuns
  ⟨SSA.SC.Pool.stuckAt_of_blocked_closed_of_rel hE hnb h ht₀,
   SSA.SC.Pool.blocked_of_stuckAt_closed_of_rel hE hnb h⟩

end SSA.V014e1d3a.SC.Pool

module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Blocking
public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
public import Silmaril.SSA.Refinement.StopTransfer.Thms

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

namespace Proofs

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
          ReachesEmpty M sem g D (Cfg.closed t₀ d k)) := by
  have l := Related.blocked_iff hE hr
  have r := Related.blocked_iff hE hr'
  constructor
  · intro sub empty
    have blocked : .deadlock ∈ observed M c w := l.mpr (.inr empty)
    exact r.mp (sub blocked)
  · intro empty o ho
    cases o with
    | exit x =>
      obtain ⟨ρ, v, p, w', τ, ends, out, fit, result⟩ := (Related.ends hE hI hr hw).mp ho
      exact (Related.ends hE hI hr' hw).mpr ⟨ρ, v, p, w', τ, he ρ ends, out, fit, result⟩
    | diverge => exact (Related.divergence hE hr').mpr (hd ((Related.divergence hE hr).mp ho))
    | deadlock => exact r.mpr ((l.mp ho).elim (fun stuck => .inl (hs stuck)) empty)
    | fault => exact (Related.excludes_faults hE hr ho).elim

theorem outcomes_subset (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (h0 : ∀ a w, M.step a w ≠ some ∅) (hle : NoFault.LeS M sem (fun _ => ∅) s c d (h, emp))
    (hv : ValidRuns M sem Post (fun _ => ∅) s d (h, emp)) (hj : Join h f w) :
    .fault ∉ observed M c w ∧ .fault ∉ observed M d w ∧ observed M c w ⊆ observed M d w := by
  let t := Classical.arbitrary 𝔸
  let g : Part 𝔸 W Fml := (f, emp)
  obtain ⟨D, hd, hw, start, hr'⟩ := Related.joined hW hv hj t
  have valid := StopTransfer.fixed_down hle (hv.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
  have fit : FitsAt sem (Cfg.closed t c (h, emp)) g (w, emp) := fitsAt_closed ⟨hj, join_emp _⟩
  have hr := Related.init hW valid hd start fit
  have ord := hle.pool (Pool.Env.still X g) D .unit t Tbl.nil none hd start (stopOk_empty none) ⟨_, fit⟩
  refine ⟨Related.excludes_faults hE hr, Related.excludes_faults hE hr',
    (subset_iff hE hI hw hr hr' (fun ρ => ord.base.ends ρ .unit) (ord.base.divAt .unit) ?_).mpr
      (fun bad => (not_reachesEmpty h0 bad).elim)⟩
  intro hs
  exact OpenLock.Correspondence.stuckAt_iff.mp (ord.extra Observations.dead (Set.mem_singleton _) .unit
    (OpenLock.Correspondence.stuckAt_iff.mpr hs))

theorem outcomes_eq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (h0 : ∀ a w, M.step a w ≠ some ∅) (heq : NoFault.EquivS M sem (fun _ => ∅) s c d (h, emp))
    (hv : ValidRuns M sem Post (fun _ => ∅) s d (h, emp)) (hj : Join h f w) :
    .fault ∉ observed M c w ∧ observed M c w = observed M d w := by
  have valid := StopTransfer.fixed_down heq.1 (hv.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
  obtain ⟨nf, _, sub⟩ := outcomes_subset hE hI hW h0 heq.1 hv hj
  exact ⟨nf, Set.Subset.antisymm sub (outcomes_subset hE hI hW h0 heq.2 valid hj).2.2⟩

end Proofs
end SSA.Refinement.ClosedOutcomes

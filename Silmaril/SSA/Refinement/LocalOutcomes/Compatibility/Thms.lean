module

public import Silmaril.SSA.Refinement.LocalOutcomes.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Compatibility

/-! # Local outcomes for the source pool predicates

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§§4.1, 4.11–4.12 and `notes/concurrent/invariant-safety.md` §3.2,
revision `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
Use these new Silmaril equivalences with `trichotomy`, `base_outcomes`
and Krishnaswami's `ThrFault`, `LFault`, `Sys.Dead` and `StuckAt`.
See NOTICES/KrishnaswamiSSA.
-/

public section

universe u

namespace SSA.Pool.LocalOutcomes

open Nom SepAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p z : Part 𝔸 W Fml} {o : Option Fml}
  {σ : Cfg 𝔸 S W Fml X} {E : Pool.Env 𝔸 W Fml X} {q q' : E.Q}

/-- The two fault tests agree on every tree, part, run token and known set. -/
theorem thrFault_iff : ThrFault M sem D c p o ↔ ThreadFault M sem D o c p :=
  CompatibilityProofs.thrFault_iff

/-- The predicates agree even when the pool does not fit any environment. -/
theorem lfault_iff : LFault M sem D σ ↔ LocalFault M sem D σ :=
  CompatibilityProofs.lfault_iff

/-- Use the absence of a source fault at an action to lift every outcome with `base_outcomes`. -/
theorem thrFault_base_iff {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
    ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o ↔ ActionFault M D ⟨k, v⟩ p.1 :=
  CompatibilityProofs.thrFault_base_iff

/-- Under W1, thread faults are independent of the finite set of known names. -/
theorem thrFault_iff_empty (hw : NomSepAlg.W1 𝔸 W) :
    ThrFault M sem D c p o ↔ ThrFault M sem ∅ c p o :=
  CompatibilityProofs.thrFault_iff_empty hw

/-- Under W1, enlarging the known set cannot remove a pool fault either. -/
theorem lfault_iff_empty (hw : NomSepAlg.W1 𝔸 W) :
    LFault M sem D σ ↔ LFault M sem ∅ σ :=
  CompatibilityProofs.lfault_iff_empty hw

/-- The joint system is dead exactly when all live threads wait and no environment move
is possible. Waiting excludes bottom. No machine law or fairness assumption is needed. -/
theorem dead_iff (fit : FitsAt sem σ (E.part q) z) (nf : ¬ LFault M sem D σ) :
    (sys M sem E).Dead (D, σ, q) ↔
      (∀ t c p, σ.pool.val t = some (c, p) → Waits M σ z.1 c) ∧
      (∀ b v, ¬ (sys M sem E).move (D, σ, q) b v) :=
  CompatibilityProofs.dead_iff fit nf

/-- At a fixed environment endpoint, characterize the source stuck observation by a nonempty
waiting pool and no environment move. Require fault freedom only at reachable states with this endpoint. -/
theorem stuckAt_iff (fit : Fits sem σ (E.part q))
    (nf : ∀ D' σ', (sys M sem E).Reach (D, σ, q) (D', σ', q') → ¬ LFault M sem D' σ') :
    StuckAt M sem E D σ q q' ↔
      ∃ D' σ' z', (sys M sem E).Reach (D, σ, q) (D', σ', q') ∧
        σ'.pool.dom ≠ ∅ ∧ FitsAt sem σ' (E.part q') z' ∧
        (∀ t c p, σ'.pool.val t = some (c, p) → Waits M σ' z'.1 c) ∧
        (∀ b v, ¬ (sys M sem E).move (D', σ', q') b v) :=
  CompatibilityProofs.stuckAt_iff fit nf

end SSA.Pool.LocalOutcomes

module

public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRLoop.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRFork.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRFrame.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.JudgSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- Equality of pools at a part, on runs: both trees are safe, and they are equal on runs. -/
def _root_.SSA.Designated.SC.PoolRelR (T : ThrModel I.toInterpretation 𝒩) {X : Type} [Nominal 𝔸 X]
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)) (D : Finset 𝔸) (c c' : T.Tr X)
    (p : Part 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeDRev T.sem Q Sp D c p ∧ I.Mt.SafeDRev T.sem Q Sp D c' p ∧
    Pool.EquivR I.Mt T.sem Sp D c c' p

variable {T : ThrModel I.toInterpretation 𝒩}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

/-- A safe tree is valid on runs, for any result. -/
theorem validRuns_univ (hSp : Monotone Sp) (h : I.Mt.SafeDRev T.sem Q Sp D c p) :
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) Sp D c p :=
  (safeD_univ h).validRuns (fun _ _ _ => subset_rfl) fun _ _ hD => hSp hD

theorem _root_.SSA.Designated.SC.PoolRelR.safe (h : PoolRelR T Q Sp D c c' p) : I.Mt.SafeDRev T.sem Q Sp D c p :=
  h.1

/-- The equality on runs is inside the equality of pools. -/
theorem _root_.SSA.Designated.SC.PoolRelR.poolRel (h : PoolRelR T Q Sp D c c' p) : PoolRel T Q Sp D c c' p :=
  ⟨h.1, h.2.1, h.2.2.1.leS (safeD_univ h.1) (safeD_univ h.2.1),
    h.2.2.2.leS (safeD_univ h.2.1) (safeD_univ h.1)⟩

/-- (D8), `Pool.LeR.refl` -/
theorem _root_.SSA.Designated.SC.PoolRelR.refl (hSp : Monotone Sp) (h : I.Mt.SafeDRev T.sem Q Sp D c p) :
    PoolRelR T Q Sp D c c p :=
  ⟨h, h, Pool.EquivR.refl (validRuns_univ hSp h)⟩

/-- (D8) -/
theorem _root_.SSA.Designated.SC.PoolRelR.symm (h : PoolRelR T Q Sp D c c' p) : PoolRelR T Q Sp D c' c p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- (D8) -/
theorem _root_.SSA.Designated.SC.PoolRelR.trans (h : PoolRelR T Q Sp D c c' p)
    (h' : PoolRelR T Q Sp D c' c'' p) : PoolRelR T Q Sp D c c'' p :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

end Fields

/-! ## What the laws ask of pools, on runs -/

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the pools
of the two regions show the same, and each is stuck where the other is. -/
def _root_.SSA.Designated.SC.PoolEqAtR {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r r' : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    (Pool.ShowsLe I.Mt T.sem D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsStuckS I.Mt T.sem (fun _ => ∅) D (r.den γ) (r'.den γ) q.1) ∧
    (Pool.ShowsLe I.Mt T.sem D (r'.den γ) (r.den γ) q.1 ∧
      Pool.ShowsStuckS I.Mt T.sem (fun _ => ∅) D (r'.den γ) (r.den γ) q.1)

end Ref

end SSA.Designated

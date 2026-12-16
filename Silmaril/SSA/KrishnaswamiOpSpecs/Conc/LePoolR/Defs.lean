module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LePool.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EffStd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LePoolR.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r r' r'' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- A valid region is valid on runs, as a thread that does not stop, at each part. -/
theorem cValidReg_validRuns (hv : CValidReg L r P) (γ : I.env Γ) (q : LPart 𝔸 W T.Fml)
    (hq : q ∈ P.sat γ) (D : Finset 𝔸) (hD : supp γ ⊆ D) (hqD : supp q.1 ⊆ D) :
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) q.1 :=
  (safeD_univ (hv γ q hq D hD hqD)).validRuns (fun _ _ _ => subset_rfl) fun _ _ _ => subset_rfl

/-- **`r` is below `r'` on runs, at `P`**: at each part of `P`, knowing the names of the environment
and of the part, or more, what the pool of `r` shows, the pool of `r'` shows, and where the pool of
`r` is stuck, the pool of `r'` is. -/
def _root_.SSA.Designated.SC.PoolLeAtR (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.ShowsLe I.Mt T.sem D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsStuckS I.Mt T.sem (fun _ => ∅) D (r.den γ) (r'.den γ) q.1

/-- To be equal on runs is to be below on runs, both ways. -/
theorem poolEqAtR_iff_le : PoolEqAtR r r' P ↔ PoolLeAtR r r' P ∧ PoolLeAtR r' r P :=
  ⟨fun h => ⟨fun γ q hq D hD hqD => (h γ q hq D hD hqD).1,
      fun γ q hq D hD hqD => (h γ q hq D hD hqD).2⟩,
    fun h γ q hq D hD hqD => ⟨h.1 γ q hq D hD hqD, h.2 γ q hq D hD hqD⟩⟩

theorem _root_.SSA.Designated.SC.PoolLeAtR.refl (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) : PoolLeAtR r r P :=
  fun _ _ _ _ _ _ => ⟨Pool.ShowsLeS.refl _ _ _ _, Pool.ShowsStuckS.refl _ _ _ _⟩

theorem _root_.SSA.Designated.SC.PoolLeAtR.trans (h : PoolLeAtR r r' P) (h' : PoolLeAtR r' r'' P) :
    PoolLeAtR r r'' P :=
  fun γ q hq D hD hqD => ⟨(h γ q hq D hD hqD).1.trans (h' γ q hq D hD hqD).1,
    (h γ q hq D hD hqD).2.trans (h' γ q hq D hD hqD).2⟩

/-- Below on runs is below as pools. -/
theorem _root_.SSA.Designated.SC.PoolLeAtR.poolLeAt (h : PoolLeAtR r r' P) : PoolLeAt r r' P :=
  fun γ q hq D hD hqD => (h γ q hq D hD hqD).1

/-- For two valid regions, to be below on runs is `Pool.LeRet` at each part. -/
theorem _root_.SSA.Designated.SC.PoolLeAtR.leR (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolLeAtR r r' P)
    (γ : I.env Γ) (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ) (D : Finset 𝔸) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) : Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  ⟨cValidReg_validRuns hv γ q hq D hD hqD, cValidReg_validRuns hv' γ q hq D hD hqD, (h γ q hq D hD hqD).1,
    (h γ q hq D hD hqD).2⟩

end Ref

end SSA.Designated

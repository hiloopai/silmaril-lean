module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolNoEff.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawNewlockR.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLawsR.Conc.EqPoolRNoEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRNoEff.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- A tree that is equal on runs to `ret x`, at a part with which it is safe, and that is not
`π`-safe: (T4) (b) fails of the equality of pools on runs at `π`. -/
theorem not_keepsEffAt_poolR_of (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) {π : Pred}
    {X : Type} [Nominal 𝔸 X] {x : X} {c : T.Tr X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X))
    (hs0 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (heq : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.ret x : T.Tr X) p →
      Pool.EquivR I.Mt T.sem (fun _ => ∅) D c (Tree.ret x) p)
    (hnot : ¬ I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (Machine.namesPost Set.univ) (fun _ => ∅) D
      c p) :
    ¬ (EqSem.poolR T hE hI hW1 hL).KeepsEffAt Es π :=
  proof_not_keepsEffAt_poolR_of hE hI hW1 hL Es hp hx hs0 heq hnot

/-- **(T4) (b) fails of the equality of pools on runs at `ro` and at `det`**, where a precise
formula `R` has a part `pR`, within some part `p`: by `newlock-destroy`, which holds on runs. -/
theorem not_keepsEffAt_poolR (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) {π : Pred}
    (hπ : π ≠ .nb) {X : Type} [Nominal 𝔸 X] (x : X) {R : T.Fml} (hP : Precise T.sem R)
    {pR p₀ p : Part 𝔸 W T.Fml} (hm : pR ∈ T.sem R) (hj : Join pR p₀ p) :
    ¬ (EqSem.poolR T hE hI hW1 hL).KeepsEffAt Es π :=
  proof_not_keepsEffAt_poolR hE hI hW1 hL Es hπ x hP hm hj

/-- **(T4) (b) fails of the equality of pools on runs at each predicate**, where a part `p` has the
whole cell of a lock `ℓ`, not held, for a precise formula: by `acquire-release₁`, which holds on
runs at the whole lock. -/
theorem not_keepsEffAt_poolR_acquire (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) (π : Pred)
    {X : Type} [Nominal 𝔸 X] (x : X) {R : T.Fml} (hP : Precise T.sem R) {ℓ : 𝔸}
    {p₀ p : Part 𝔸 W T.Fml} (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p) :
    ¬ (EqSem.poolR T hE hI hW1 hL).KeepsEffAt Es π :=
  proof_not_keepsEffAt_poolR_acquire hE hI hW1 hL Es π x hP hfull

/-- **(T4) (b) fails of the equality of pools on runs**, where a precise formula has a part. -/
theorem not_keepsEff_poolR (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSem I) {R : T.Fml}
    (hP : Precise T.sem R) {pR p₀ p : Part 𝔸 W T.Fml} (hm : pR ∈ T.sem R) (hj : Join pR p₀ p) :
    ¬ (EqSem.poolR T hE hI hW1 hL).KeepsEff Es := fun hK =>
  not_keepsEffAt_poolR hE hI hW1 hL Es (π := .det) (fun e => nomatch e) PUnit.unit hP hm hj
    (hK .det)

end Ref

end SSA.Designated

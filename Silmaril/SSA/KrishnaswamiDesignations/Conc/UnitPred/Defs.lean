module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LePool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLawGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/UnitPred.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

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
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- **The unit of the region `r` has `π` at `P`**: at each part of `P`, knowing the names of the
environment and of the part, or more, the pool of `⟦r⟧_γ`, for a thread that does not stop, has
the predicate `π` of `SC/Thread/UnitPred.lean`. -/
def _root_.SSA.Designated.SC.CUnitReg (π : Pred) (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.UnitP I.Mt T.sem (fun _ => ∅) π D (r.den γ) q.1

/-! ## (c1): from the effect clause of today -/

section FromEff

variable {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
  {hL : ∀ a, I.mach.LocalAct a} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
  {q : LPart 𝔸 W T.Fml}

/-- **(c1), `ro`.**  A tree that is safe and has the effect clause at `ro`, with `Ψ_ro` of the
model,
has `ro` of the unit: its pool shows what the pool of one `ret x` shows, or what that of `⊥` shows.
-/
theorem _root_.SSA.Designated.SC.EffAt.unit_ro (h : EffAt (EffSem.std hE hI hW1 hL) .ro L γ D c q)
    (hs : SafeAt L γ D c q) (hqD : supp q.1 ⊆ D) :
    Pool.RoU I.Mt T.sem (fun _ => ∅) D c q.1 :=
  Pool.RoU.of_piSafe hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    (Model.mt_persAct hL hW1) T.sem_smul (supp_state_sub hqD) (safeD_univ hs) h

/-- **(c1), `det`.**  A tree that is safe and has the effect clause at `det`, with `Ψ_det` of the
model, has `det` of the unit: its pool shows what the pool of its first segment shows, a tree of
the model with `Ψ_det`. -/
theorem _root_.SSA.Designated.SC.EffAt.unit_det (h : EffAt (EffSem.std hE hI hW1 hL) .det L γ D c q)
    (hs : SafeAt L γ D c q) (hqD : supp q.1 ⊆ D) :
    Pool.DetU I.Mt T.sem (fun _ => ∅) D c q.1 :=
  Pool.DetU.of_piSafe hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    (Model.mt_persAct hL hW1) T.sem_smul (supp_state_sub hqD) (safeD_univ hs) h

/-- **(c1), `nb`.**  A tree that is safe and has the effect clause at `nb`, with `Ψ_nb` of the
model, has `nb` of the unit: where a run of its pool comes to a state of the environment, some run
ends there or diverges there.  The tree may have thread nodes: no thread node with `nb` waits. -/
theorem _root_.SSA.Designated.SC.EffAt.unit_nb (h : EffAt (EffSem.std hE hI hW1 hL) .nb L γ D c q)
    (hs : SafeAt L γ D c q) : Pool.NbU I.Mt T.sem (fun _ => ∅) D c q.1 :=
  Pool.NbU.of_piSafe hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    (Model.mt_persAct hL hW1) T.sem_smul (safeD_univ hs) h

end FromEff

end Ref

end SSA.Designated

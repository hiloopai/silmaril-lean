module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitOut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitNb.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.LePool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolRoCutLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/UnitPred.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The predicates of the unit of a region (notes/concurrent/hiding.md 1.5, (c1), (d), (e), (N1))

The predicates of `Thread/UnitPred.lean`, for the tree of a region at each part of its
precondition.  Nothing here changes the effect clause of a judgement (`CEffReg`), which is read by
`π`-safety: these are statements beside it.

* `CUnitReg π r P`: at each part of `P`, the unit of `⟦r⟧_γ` has `π`, read on what its pool shows.
* `EffAt.unit_ro`, `EffAt.unit_det`, `EffAt.unit_nb`, `CEffReg.unit`, `CEffReg.unit_nb_of_ro`,
  `CJudg.unit_of_valid`: **(c1)**: the effect clause of today, with the predicates `Ψ_ro`, `Ψ_det`
  and `Ψ_nb` of the model, gives the predicate of the unit, for each of the three.  For `nb` the
  tree may have thread nodes (`Thread/UnitNb.lean`).
* `PoolEqAt.unit_iff`, `CEqReg.unit_iff`, `CLaw.unit_iff`: **(d)**: two valid regions whose pools
  show
  the same have the same predicates of the unit; so an equation that holds of the equality of pools
  keeps them, and so does each law that the equality of pools satisfies.
* `unitP_forkJoin`, `unitP_newlockDestroy`, `unit_acquireRelease`, `unit_forkFirst`: **(e)**, the
  four
  examples.  `let a = fork[P, Q] c; join a; r` has the predicates of the unit of `c ; r`.
* `CUnitReg.out_nb`, `CUnitReg.out_det`, `CUnitReg.out_ro`, `CUnitReg.out_ro_one`: **(T5)**, as it
  follows from (P5) and (P6) (for `ro`, the `out` has one element: one exit in the same state, or
  the divergence):
  from each state `h · g` where `(h, ∅)` with a token is a part of the precondition, the `out` of
  the
  scheduler is not a fault and, for `nb`, is not empty; for `det` it is the `out` of the scheduler
  on a
  tree of the model with `Ψ_det`; for `ro`, on one `ret x` or on `⊥`.
* `poolLeAt_acquire_release`, `ceqReg_acquire_release_le`: **`acquire ℓ; release ℓ; r ≤ r`, at any
  share
  of the lock**, as pools and in the equality of pools: `(acquire ℓ; release ℓ; r) ⊕ r = r`.
* `unit_choice_acquire_release`, `not_effAt_choice_acquire`: **(N1)**: so the choice has the
  predicates
  of the unit of `r`, and it is `π`-safe for no `π`: its first segment has an end at `acquire`.
-/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

/-- **The unit of the region `r` has `π` at `P`**: at each part of `P`, knowing the names of the
environment and of the part, or more, the pool of `⟦r⟧_γ`, for a thread that does not stop, has
the predicate `π` of `Thread/UnitPred.lean`. -/
def CUnitReg (π : Pred) (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) : Prop :=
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
theorem EffAtD16.unit_ro (h : EffAtD16 (EffSemD16.std hE hI hW1 hL) .ro L γ D c q)
    (hs : SafeAtD16 L γ D c q) (hqD : supp q.1 ⊆ D) :
    Pool.RoU I.Mt T.sem (fun _ => ∅) D c q.1 :=
  Pool.RoU.of_piSafe hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    (ModelD16.mt_persAct hL hW1) T.sem_smul (supp_state_subD16 hqD) (safeD_univD16 hs) h

/-- **(c1), `det`.**  A tree that is safe and has the effect clause at `det`, with `Ψ_det` of the
model, has `det` of the unit: its pool shows what the pool of its first segment shows, a tree of
the model with `Ψ_det`. -/
theorem EffAtD16.unit_det (h : EffAtD16 (EffSemD16.std hE hI hW1 hL) .det L γ D c q)
    (hs : SafeAtD16 L γ D c q) (hqD : supp q.1 ⊆ D) :
    Pool.DetU I.Mt T.sem (fun _ => ∅) D c q.1 :=
  Pool.DetU.of_piSafe hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    (ModelD16.mt_persAct hL hW1) T.sem_smul (supp_state_subD16 hqD) (safeD_univD16 hs) h

/-- **(c1), `nb`.**  A tree that is safe and has the effect clause at `nb`, with `Ψ_nb` of the
model, has `nb` of the unit: where a run of its pool comes to a state of the environment, some run
ends there or diverges there.  The tree may have thread nodes: no thread node with `nb` waits. -/
theorem EffAtD16.unit_nb (h : EffAtD16 (EffSemD16.std hE hI hW1 hL) .nb L γ D c q)
    (hs : SafeAtD16 L γ D c q) : Pool.NbU I.Mt T.sem (fun _ => ∅) D c q.1 :=
  Pool.NbU.of_piSafe hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    (ModelD16.mt_persAct hL hW1) T.sem_smul (safeD_univD16 hs) h

end FromEff

end Ref

end SSA

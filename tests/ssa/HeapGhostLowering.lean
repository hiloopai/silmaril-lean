module

import Silmaril.SSA.HeapGhostLowering.Thms

/-! Public clients for the five-action heap of Neel Krishnaswami's *ssa-v2*. -/

open SSA SSA.Std SSA.Ref SSA.BaseStructure Standard SSA.BasePreservation Escape AllocationCongruence
open SSA.HeapGhostLowering
open Silmaril.SSA.SpawnLaws (NoInhale)

variable {Γ Δ : Ctx sig} {l k : sig.LTy} {m : Mode} {L : LTyR (model ℕ) Γ l}
  {P : Assn (model ℕ) Γ} {ε : Fx}

-- Handle a nested reduction without weakening the client's typing.
private theorem twoPasses (v : Tm sig .pure Γ (.base .val)) (r : RTm (model ℕ) (Addr :: Γ) l .reg)
    (d : WithHeap (.reg m L (expand v (RTm.havoc (ptAny (.var .z)) (.op .free (.var .z) r.wk))) P ε)) :
    WithHeap (.reg m L (.op .alloc v (.op .free (.var .z) r.wk)) P ε) := by
  have h : Pass (RTm.havoc (ptAny (.var .z)) (.op .free (.var .z) r.wk)) (.op .free (.var .z) r.wk) :=
    .head (.exchange (.free _ r))
  exact (region ((Relation.ReflTransGen.single (Pass.head (.allocate v _))).tail (.op (f := .alloc) v h)) d).1

-- An unbounded fixed-point term can contain the empty name inhale.
private theorem underFeedback {A : sig.Ty} (t : RTm (model ℕ) Γ l (.lab k))
    (r : RTm (model ℕ) (Addr :: A :: Γ) (.prod k (.arr A)) .reg) (M : LTyR (model ℕ) Γ (.arr A))
    (d : WithHeap (.lab m L (.fix t (.lam (.inhale Addr .emp r))) M)) :
    WithHeap (.eqLab L (.fix t (.lam (.inhale Addr .emp r))) (.fix t (.lam (.new r))) M) :=
  (label (.single (.fix (Pass.refl t) (.lam (.head (.pick r))))) d).2

-- The input need not fix the old contents. The acquired word may
-- mention any address. The private output survives only as a key.
private theorem exampleComparison (σ : Subst [Addr] Δ) :
    let p := Example.code ℕ
    let U := Example.input ℕ
    ¬ HeapTypicality.Exact U ∧ ¬ Footprints.Known ((U.wk (A := .unit)).wk (A := .unit)) ∧
      (∀ γ, IsolatedCell.Hidden p.Q γ) ∧ ¬ ObservationRelay.Ready p (ObservationRelay.relay true p.c) ∧
      WithHeap (subst (heapSubst ℕ) (ProducerTest.equation p) σ) ∧
      WithHeap (.eqReg (.arr .unit .top .one) (p.c.subst σ)
        (RTm.specTm (U.substS σ) (p.Q.substS σ.lift.lift)) (U.substS σ)) :=
  ⟨Example.not_exact ℕ, Example.unconfined ℕ, HeapWeakening.Example.isolated ℕ, Example.rejected ℕ,
    Example.exact_comparison ℕ σ, Example.comparison ℕ σ⟩

-- Replacement keeps its own exact-input and uniqueness requirements.
private theorem weakenCall (s : Site ℕ) (u : RTm (model ℕ) s.Γ (.arr s.A) .reg)
    (h : Lowers s.c u) (clean : NoInhale u) (c : Checked s.produce) (a : Checked s.left) (b : Checked s.right) :
    WithHeap (wk Addr s.equation) :=
  (Checked.replace s (.inl (Eligible.of_noInhale h clean)) c a b).weaken Addr

-- Failure in any of the four judgments must withstand every permitted
-- reduction, even if there are many different ways to lower the code.
private theorem necessary {j : Site.J ℕ} (d : WithHeap j) (A : sig.Ty) (bad : ¬ WithHeap (wk A j)) :
    ∃ s : Site ℕ, WithHeap s.equation ∧
      ∀ u, Lowers s.c u → ¬ ProtectedNames.Relayed true (ObservationRelay.relay true u) := by
  obtain ⟨s, _, _, _, orig, _, _, no⟩ := failure d A bad
  exact ⟨s, orig, fun u z ok => no ⟨u, z, .inl ok⟩⟩

#print axioms SSA.HeapGhostLowering.offers
#print axioms SSA.HeapGhostLowering.Blockable.peel
#print axioms SSA.HeapGhostLowering.label
#print axioms SSA.HeapGhostLowering.failure
#print axioms SSA.HeapGhostLowering.Checked.weaken
#print axioms SSA.HeapGhostLowering.strong
#print axioms SSA.HeapGhostLowering.indexed_substitute
#print axioms SSA.HeapGhostLowering.Example.comparison

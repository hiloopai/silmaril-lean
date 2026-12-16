module

public import Silmaril.SSA.ClosedPoolSafety.Examples.Defs

/-! In the standard machine, an existential outcome can coexist with a blocked run. -/

public section

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Ref SSA.Std Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private theorem emptyStep (w : Heap 𝔸) :
    (model 𝔸).Mt.step ⟨.inr (.inhale .unit), impossible⟩ w = some ∅ := by
  rw [show (model 𝔸).Mt.step ⟨.inr (.inhale .unit), impossible⟩ w =
      (model 𝔸).M.step ⟨.inr (.inhale .unit), impossible⟩ w from
    only_step_of (M := (model 𝔸).M) (a := ⟨.inr (.inhale .unit), impossible⟩) trivial w]
  change some (inhaleSet impossible w) = some ∅
  congr 1
  exact Set.eq_empty_of_subset_empty fun _ ⟨_, _, _, he, _⟩ => he

private theorem choiceStep (w : Heap 𝔸) :
    (model 𝔸).Mt.step ⟨.inl SEOp.ch, PUnit.unit⟩ w =
      some ({o | o = Res.mk ∅ (Sum.inl PUnit.unit, w) ∨ o = Res.mk ∅ (Sum.inr PUnit.unit, w)} :
        Set (Res 𝔸 ((PUnit ⊕ PUnit) × Heap 𝔸))) :=
  (mt_step_act (I := model 𝔸) SEOp.ch PUnit.unit w).trans (SSA.Std.step_ch _ w)

private theorem choiceSupport : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (mayBlock (𝔸 := 𝔸)) := by
  intro π _
  have hi : π • impossible (𝔸 := 𝔸) = impossible := by
    ext x : 2
    simp [Fam.smul_sat, impossible]
  unfold mayBlock
  refine (Tree.smul_node (S := (model 𝔸).sig) π _ _).trans ?_
  congr 1
  funext b
  rcases b with ⟨⟩ | ⟨⟩
  · exact Tree.smul_ret π _
  · change π • (model 𝔸).inhale .unit impossible = (model 𝔸).inhale .unit impossible
    rw [Model.smul_inhale, hi]

private theorem branches (w : Heap 𝔸) :
    (model 𝔸).Mt.Step mayBlock w ∅ (Tree.ret PUnit.unit) w ∧
    (model 𝔸).Mt.Step mayBlock w ∅ ((model 𝔸).inhale .unit impossible) w := by
  have hav : Avoids (∅ : Finset 𝔸) (mayBlock (𝔸 := 𝔸)) :=
    ⟨∅, choiceSupport, Finset.disjoint_empty_left _⟩
  exact ⟨step_node_iff.2 ⟨Sum.inl PUnit.unit, ⟨_, choiceStep w, .inl rfl,
    Finset.empty_subset _, Finset.disjoint_empty_left _⟩, hav, rfl⟩,
    step_node_iff.2 ⟨Sum.inr PUnit.unit, ⟨_, choiceStep w, .inr rfl,
    Finset.empty_subset _, Finset.disjoint_empty_left _⟩, hav, rfl⟩⟩

/-- Neither branch changes the heap. All environment moves can be replayed
beside a return, independently of which branch the original run chose. -/
private theorem replay {E : Env 𝔸 (Heap 𝔸)} {D B N : Finset 𝔸}
    {c c' : Tree (model 𝔸).sig.R PUnit} {w w' : Heap 𝔸} {q q' : E.Q}
    (r : (model 𝔸).Mt.ARuns E D c w q B N c' w' q')
    (hc : c = mayBlock ∨ c = Tree.ret PUnit.unit ∨ c = (model 𝔸).inhale .unit impossible) :
    (model 𝔸).Mt.AExits E D (Tree.ret PUnit.unit) w q ∅ N PUnit.unit w q' := by
  induction r with
  | refl => exact .ret _ _ _ _
  | move hm hj hd hd' _ ih => exact .move hm hj hd hd' (ih hc)
  | @step D c c' c'' h h' w w' h'' q q'' B B' N hj hs hj' _ _ ih =>
    rcases hc with rfl | rfl | rfl
    · obtain ⟨b, ⟨O, hO, hm, hsub, _⟩, _, rfl⟩ := step_node_iff.1 hs
      rw [choiceStep] at hO
      obtain rfl := Option.some.inj hO
      rcases hm with e | e
      all_goals
        obtain ⟨he, rfl⟩ := res_eq_empty e hsub
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain rfl := join_cancel hj hj'
        rw [Finset.union_empty] at ih
      · exact ih (.inr (.inl rfl))
      · exact ih (.inr (.inr rfl))
    · exact ((model 𝔸).Mt.not_step_ret hs).elim
    · obtain ⟨O, _, hO, hm, _⟩ := step_op_iff.1 hs
      rw [emptyStep] at hO
      obtain rfl := Option.some.inj hO
      exact hm.elim

theorem mayBlock_counterexample (D : Finset 𝔸) (h : Heap 𝔸) :
    (model 𝔸).Mt.psiNb PUnit D mayBlock h ∧ (model 𝔸).Mt.Blocked mayBlock h ∧
      ¬ mustNb (model 𝔸).Mt PUnit D mayBlock h := by
  have hb : (model 𝔸).Mt.Blocked mayBlock h :=
    Halts.step (branches h).2 (blocked_op_iff.2 (emptyStep h))
  refine ⟨?_, hb, fun hn => ?_⟩
  · intro g w _
    constructor
    · intro hf
      rcases halts_node_iff.1 hf with hf | ⟨_, b, v, _, _, hf⟩
      · rw [choiceStep] at hf
        cases hf
      · rcases b with ⟨⟩ | ⟨⟩
        · exact not_halts_ret hf
        · have hf' : (model 𝔸).Mt.step ⟨.inr (.inhale .unit), impossible⟩ v = none :=
            faults_op_iff.1 hf
          rw [emptyStep] at hf'
          cases hf'
    · intro E _ D' q q' _ _ _ hfit _ N _ _ r
      obtain ⟨v, hj⟩ := hfit
      have hr := replay r (.inl rfl)
      rw [← Finset.union_empty D'] at hr
      exact .inl ⟨_, N, PUnit.unit, w,
        AExits.step hj (branches v).1 hj (Finset.disjoint_empty_left _) hr⟩
  · obtain ⟨_, w, a, κ, hr, he, he'⟩ := hb
    exact hn ⟨_, w, a, κ, hr, he, .inr ⟨emp, w, join_emp w, he'⟩⟩

/-- Lifting the weak predicate to threads does not fix the missing branch. -/
theorem mayBlock_pool (h : Heap 𝔸) :
    (model 𝔸).Mt.PiSafe (thr 𝔸).sem (stdPsi (model 𝔸) .nb) (thrGen .nb)
      (fun _ => Set.univ) (fun _ => ∅) (supp h) (Tree.thrF mayBlock) (h, emp) ∧
    (model 𝔸).M.PoolDeadlocks (St.init (Tree.thr mayBlock)) h := by
  have hc := choiceSupport (𝔸 := 𝔸)
  constructor
  · have hD := hc.mono (Finset.coe_subset.2 (Finset.empty_subset (supp h)))
    refine piSafe_thrF hD ?_ fun _ _ _ _ => Set.mem_univ _
    have laws := (EffSem.std (I := model 𝔸) equivariant noInvent Heap.w1 localAct).laws .nb
    exact laws.bind hD (Tree.funSupports_ret_inl _) (mayBlock_counterexample (supp h) h).1
      (fun _ _ _ _ => laws.ret _ _ _)
  · let c := (model 𝔸).inhale .unit impossible
    let σ : St 𝔸 (model 𝔸).sig PUnit := St.init (Tree.thr mayBlock)
    let t : Tree (thrSig 𝔸 (model 𝔸).sig).R PUnit := Tree.thr c
    have hs : (model 𝔸).M.PoolStep σ h ∅ (σ.setTree Thr.main t) h := by
      have hi := St.tree_init_main (𝔸 := 𝔸) ⟨∅, Tree.thr_supports hc⟩
      change σ.tree Thr.main = some (Tree.thr mayBlock) at hi
      have hi := hi.trans (congrArg some (Tree.thr_node (S := (model 𝔸).sig) _ _))
      refine PoolStep.base (M := (model 𝔸).M) (k := .inl SEOp.ch) (b := Sum.inr PUnit.unit) hi ?_ (Finset.disjoint_empty_left _)
      exact ⟨_, SSA.Std.step_ch PUnit.unit h, .inr rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    refine ⟨_, _, .step hs (.refl _ _), .inr ?_⟩
    have ht : HasSupp (𝔸 := 𝔸) t :=
      ⟨_, Tree.thr_supports (Tree.supports_op (supp_supports _))⟩
    have hi := St.tree_setTree_self (σ := σ) (i := Thr.main) (by rw [St.threads_init]; simp) ht
    change (σ.setTree Thr.main t).tree Thr.main = some (Tree.thr ((model 𝔸).inhale .unit impossible)) at hi
    have hi := hi.trans (congrArg some (Tree.thr_node (S := (model 𝔸).sig) _ _))
    exact ⟨_, _, _, _, hi,
      (only_step_of (M := (model 𝔸).M) (a := ⟨.inr (.inhale .unit), impossible⟩) trivial h).symm.trans
        (emptyStep h)⟩

end SSA.ClosedPoolSafety.Proofs

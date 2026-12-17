module

public import Silmaril.SSA.Refinement.ExternalCuts.Example.Thms
public import Silmaril.SSA.Refinement.ExternalCuts.Witness.Defs
public import Silmaril.SSA.Refinement.ExternalCuts.Region.Thms

/-!
# A reached external acquire

An independent answer to the question about external cuts in Krishnaswami's T4. The first two pool
steps are the left reply of the standard flip and a fresh fork.
-/

public section

namespace SSA.ExternalCuts.HalfLock.Proofs

open Designated.Ref Designated.SC Designated.SC.Std
open Nom Pool SepAlg
open scoped ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private theorem flip_step {S : ActSig} {W Fml X : Type} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
    {sem : Fml → Set (Part 𝔸 W Fml)} (f : M.Sched) {E : Pool.Env 𝔸 W Fml X}
    {q : E.Q} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {p : Part 𝔸 W Fml}
    {c d : Tree (thrSigF 𝔸 Fml S).R X} (D : Finset 𝔸) (hF : Fits sem σ (E.part q))
    (ht : σ.pool.val t = some (Tree.bind (Tree.thrF (Tree.op f.ch)) (f.pick c d), p)) :
    ∃ D', (sys M sem E).step (D, σ, q) (D', σ.setThr t c p, q) := by
  rw [f.thrF_op_bind] at ht
  obtain ⟨z, hz⟩ := hF
  obtain ⟨e, he, hj⟩ := hz.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  have ha : M.ActStep f.ch z.1 ∅ f.l z.1 :=
    ⟨_, f.step_eq _, Or.inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  have hs := Step.base (sem := sem) ht he hj ha (prod_join_iff.1 hj).1
  rw [f.pick_l] at hs
  exact ⟨_, EStep.mk hz hs (Finset.disjoint_empty_left _)⟩

/-- The precondition is inhabited at every valuation. -/
theorem input_mem (γ : (model 𝔸).env context) : input γ ∈ n1Pre.sat γ := by
  rw [n1Pre, halfF_assn]
  exact ⟨(emp, (input γ).2), ((input γ).1, Obs.none), ⟨rfl, rfl⟩,
    ⟨rfl, rfl, thr_precise _⟩, prod_join_iff.2 ⟨join_comm (join_emp _), Obs.join_none_right _⟩⟩

/-- In any fitting frame, the child reaches its acquire while the parent
is already at bottom. No environment move or change of lock table is needed. -/
theorem mixed_reaches (γ : (model 𝔸).env context) {D : Finset 𝔸}
    (hγ : supp γ ⊆ D) (hp : supp (input γ).1 ⊆ D)
    (E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml ((model 𝔸).lab (.arr .unit))) (q : E.Q)
    (T : Tbl 𝔸 (Heap 𝔸) (thr 𝔸).Fml) (t : 𝔸)
    (hF : Fits (thr 𝔸).sem (Cfg.one T t (mixed.den γ) (input γ).1 none) (E.part q)) :
    ∃ D' σ u r z, (sys (model 𝔸).Mt (thr 𝔸).sem E).Reach
      (D, Cfg.one T t (mixed.den γ) (input γ).1 none, q) (D', σ, q) ∧
      σ.pool.val u = some (acquireN (lockName γ) (releaseN (lockName γ) ⊥), r) ∧
      σ.AtBot ∧ σ.lk = T.lk ∧ FitsAt (thr 𝔸).sem σ (E.part q) z := by
  let σ₀ := Cfg.one T t (mixed.den γ) (input γ).1 none
  obtain ⟨_, hm⟩ := mixed_typed (𝔸 := 𝔸)
  have hG : GoodRev (model 𝔸).Mt (thr 𝔸).sem D σ₀ (E.part q) :=
    good_one_of_safeDRev (safeD_univ ((typed_sound hm).1 γ _ (input_mem γ) D hγ hp))
      subset_rfl (fun _ => rfl) hF
  have ht : σ₀.pool.val t = some (mixed.den γ, (input γ).1) := FMap.val_single_self _ _
  rw [mixed, CTm.den_choice] at ht
  obtain ⟨D₁, hs⟩ := flip_step (model 𝔸).flipS D hG.fits ht
  have ht' : (σ₀.setThr t (waiting.den γ) (input γ).1).pool.val t =
      some (waiting.den γ, (input γ).1) := FMap.val_insert_self _ _ _
  rw [waiting_den] at ht' hs
  obtain ⟨D', σ, u, r, z, hst, hu, ⟨pp, hpp⟩, he, hf⟩ := fork_progress (hs.goodRev hG) ht'
  exact ⟨D', σ, u, r, z, (Relation.ReflTransGen.single (.inl hs)).tail (.inl hst),
    hu, ⟨t, pp, hpp⟩, he, hf⟩

/-- Beside the stationary holder the reached cut is external and is an
actual wait, in a fitting pool with a diverging companion. -/
theorem mixed_waits (γ : (model 𝔸).env context) (s : Finset 𝔸) (t : 𝔸) :
    let ℓ := lockName γ
    let M := (model 𝔸).Mt
    let sem := (thr 𝔸).sem
    let T := heldTbl (W := Heap 𝔸) ℓ (invariant γ)
    let E := Pool.Env.still ((model 𝔸).lab (.arr .unit)) (holder γ)
    let σ₀ := Cfg.one T t (mixed.den γ) (input γ).1 none
    ∃ D D' σ u r z, s ⊆ D ∧ Start E D T t (input γ).1 none PUnit.unit ∧
      Fits sem σ₀ (holder γ) ∧ (sys M sem E).Reach (D, σ₀, PUnit.unit) (D', σ, PUnit.unit) ∧
      FitsAt sem σ (holder γ) z ∧ σ.AtBot ∧
      σ.pool.val u = some (acquireN ℓ (releaseN ℓ ⊥), r) ∧
      External σ (holder γ) u ⟨.inr .acquire, ℓ⟩ ∧ Waits M D' σ z (acquireN ℓ (releaseN ℓ ⊥)) := by
  dsimp only
  let ℓ := lockName γ
  let T := heldTbl (W := Heap 𝔸) ℓ (invariant γ)
  let E := Pool.Env.still ((model 𝔸).lab (.arr .unit)) (holder γ)
  let D := insert t (insert ℓ (s ∪ supp γ ∪ supp (input γ).1 ∪ supp (invariant γ)))
  have hD : s ⊆ D := by intro b hb; simp [D, hb]
  have hγ : supp γ ⊆ D := by intro b hb; simp [D, hb]
  have hp : supp (input γ).1 ⊆ D := by intro b hb; simp [D, hb]
  have hR : supp (invariant γ) ⊆ D := by intro b hb; simp [D, hb]
  have hK : Start E D T t (input γ).1 none PUnit.unit :=
    start_held (by simp [D, ℓ]) (by simp [D]) hR
  have hF : Fits (thr 𝔸).sem (Cfg.one T t (mixed.den γ) (input γ).1 none) (holder γ) :=
    ⟨_, fitsAt_held (thr_precise _) _⟩
  obtain ⟨D', σ, u, r, z, hr, hu, hb, he, hf⟩ := mixed_reaches γ hγ hp E PUnit.unit T t hF
  refine ⟨D, D', σ, u, r, z, hD, hK, hF, hr, hf, hb, hu, ?_, ?_⟩
  · exact ⟨.env, σ.env_mem_slots, (fun h => by cases h), Finset.mem_singleton_self ℓ⟩
  · apply Waits.acquire (R := invariant γ) rfl
    rw [he]
    exact FMap.val_single_self _ _

/-- The cut fails for every generator predicate, even `nb`. -/
theorem mixed_not_effect (π : Pred) : ¬ RegionCuts π (mixed (𝔸 := 𝔸)) n1Pre := by
  intro h
  obtain ⟨a⟩ : Nonempty 𝔸 := inferInstance
  let γ : (model 𝔸).env context := ((PUnit.unit, a), a)
  let s : Finset 𝔸 := supp γ ∪ supp (input γ).1
  have hc := h γ _ (input_mem γ) s Finset.subset_union_left Finset.subset_union_right
  obtain ⟨D, D', σ, u, r, _, hD, hK, hF, hr, _, _, hu, he, _⟩ := mixed_waits γ s a
  exact hc _ D _ a _ none hD hK (fun _ => rfl) hF D' σ _ hr u _ _ r hu he

/-- Typed, run-equal regions need not agree on external nonblocking cuts.
The comparison side has the ordinary nonblocking effect as well. -/
theorem counterexample :
    CEqReg (RunOrder.SC.Std.poolEq 𝔸) n1Ty mixed quiet n1Pre ∧
      (∃ ε, Typed (mixed (𝔸 := 𝔸)) ε) ∧
      (∃ ε, Typed (quiet (𝔸 := 𝔸)) ε ∧ ε.has .nb) ∧
      RegionCuts .nb (quiet (𝔸 := 𝔸)) n1Pre ∧ ¬ RegionCuts .nb (mixed (𝔸 := 𝔸)) n1Pre := by
  exact ⟨mixed_eq_quiet, mixed_typed, quiet_typed, quiet_effect _, mixed_not_effect _⟩

/-- The same choice has nonblocking in the run sense. Its external wait
therefore cannot be made into a joint wait test. -/
theorem mixed_run_nb :
    RegionNb (mixed (𝔸 := 𝔸)) n1Pre ∧ ¬ RegionExposes (mixed (𝔸 := 𝔸)) n1Pre := by
  obtain ⟨ε, hd, hnb⟩ := quiet_typed (𝔸 := 𝔸)
  obtain ⟨hv, he⟩ := typed_sound hd
  have hn := (nb_of_effect hv he hnb).1
  refine ⟨(nb_iff mixed_eq_quiet).2 hn, fun hx => mixed_not_effect (𝔸 := 𝔸) .nb ?_⟩
  have h := (RunOrder.SC.Std.ceqReg_poolEq_iff.1 (mixed_eq_quiet (𝔸 := 𝔸))).2.2
  exact cuts_of_refines (fun γ q hq D hD hp => (h γ q hq D hD hp).1) hn hx

/-- No external-cut reading between the ordinary nonblocking promise and
the generator test can be invariant under the standard semantic equation. -/
theorem separates (H : Code 𝔸 → Prop)
    (accept : ∀ c ε, Typed c ε → ε.has .nb → H c)
    (check : ∀ c, H c → RegionCuts .nb c n1Pre) : H quiet ∧ ¬ H mixed := by
  obtain ⟨ε, hd, hnb⟩ := quiet_typed (𝔸 := 𝔸)
  exact ⟨accept quiet ε hd hnb, fun h => mixed_not_effect .nb (check mixed h)⟩

end

end SSA.ExternalCuts.HalfLock.Proofs

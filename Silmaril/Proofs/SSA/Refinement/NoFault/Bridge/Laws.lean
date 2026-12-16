module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Faults.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms

/-!
# Additional observations in indexed law proofs

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§§4.3, 4.11–4.12 (O3), revision `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
See `NOTICES/KrishnaswamiSSA`. Adapts his change-of-names proof and
two lock steps from `SC/Thread/PoolLaw.lean` and `PoolLawNewlock.lean`.
The transfer of the additional tests on the no-fault domain is new.
-/

public section

namespace SSA.Refinement.NoFault.BridgeProofs

universe u

open Nom SepAlg Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {E : Pool.Env A W F X} {q : E.Q} {D K : Finset A} {σ σ' : Cfg A S W F X}
  {t : A} {R : F} {r : Tree (thrSigF A F S).R X} {p : Part A W F}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem isim
    {Rel : ℕ → Finset A × Cfg A S W F X × E.Q → Finset A × Cfg A S W F X × E.Q → Prop}
    (sim : (sys M sem E).ISim (sys M sem E) Rel)
    (same : ∀ n u v, Rel n u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (extra : ∀ n u v, (sys M sem E).Reach (D, σ, q) u → (sys M sem E).Reach (D, σ', q) v →
      Rel n u v → ∀ H ∈ tests, u.2.1.pool.dom ≠ ∅ → ¬ u.2.1.AtBot →
        H u.2.1 (Disabled (sys M sem E) u) → At M sem H E v.1 v.2.1 v.2.2 u.2.2)
    {n : ℕ} (hr : Rel n (D, σ, q) (D, σ', q)) :
    PoolOrder M sem tests E D σ σ' q := by
  refine ⟨PoolLe.of_isim sim same hr, ?_⟩
  rintro H hH q' ⟨L, τ, run, live, nb, obs⟩
  obtain ⟨v, k, pre, rel⟩ := sim.reach hr run
  obtain ⟨K, ρ, post, hit⟩ := extra k _ _ run pre rel H hH live nb obs
  exact ⟨K, ρ, pre.trans post, hit⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem fit_endpoint {u v : Finset A × Cfg A S W F X × E.Q}
    (hf : Fits sem u.2.1 (E.part u.2.2)) (hr : (sys M sem E).Reach u v) :
    Fits sem v.2.1 (E.part v.2.2) := by
  rcases hr.cases_tail with rfl | ⟨_, _, st | ⟨_, mv⟩⟩
  · exact hf
  · cases st with | mk h s _ => exact s.fits ⟨_, h⟩
  · cases mv with | mk _ _ _ h _ => exact h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem lock_steps {T : Tbl A W F} {o : Option F}
    (nf : ¬ LFault M sem D (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o))
    (hF : Fits sem (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q) (D₂, Cfg.one T t r p o, q) := by
  obtain ⟨z, hF⟩ := hF
  have root : ¬ ThrFault M sem D (newlockN R fun ℓ => destroyN ℓ r) p ((tokOne t o).val t) :=
    fun h => nf ⟨t, _, _, FMap.val_single_self _ _, h⟩
  obtain ⟨hP, pR, p₀, hpR, hj⟩ := not_thrFault_newlock root
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (D ∪ supp z.1 ∪ T.lk.dom)
  have hl : T.lk.val ℓ = none :=
    FMap.not_mem_dom_iff.1 fun h => hℓ (Finset.mem_union_right _ h)
  have hz : ℓ ∉ z.2.2.1.dom := FMap.not_mem_dom_iff.2 (by
    have hc : z.2.2.1.val ℓ = (T.lk.val ℓ).map fun e => LCell.full e.2.isHeld e.1 :=
      hF.agree.cells ℓ
    rw [hl] at hc
    exact hc)
  have ht : (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o : Cfg A S W F X).pool.val t =
      some (newlockN R fun ℓ => destroyN ℓ r, p) := FMap.val_single_self _ _
  obtain ⟨Er, -, hpE⟩ := Cfg.take_thr hF.prod ht
  obtain ⟨E', -, hp₀⟩ := join_assoc (join_comm hj) hpE
  obtain ⟨p₁, hj', -⟩ := join_xchg hp₀ (join_cell_of_not_mem (LCell.full false R) hz)
  have hstep1 := Step.newlock (M := M) (g := E.part q) ht
    (TAct.newlock (sem := sem) (T := T) ℓ R pR hP hl hpR hj hj')
  have e1 := EStep.mk (D := D) hF hstep1 (Finset.disjoint_singleton_left.2 fun h =>
    hℓ (Finset.mem_union_left _ h))
  obtain ⟨z₁, hF₁⟩ := hstep1.fits ⟨z, hF⟩
  rw [show (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o : Cfg A S W F X) =
    ⟨T, FMap.single t (newlockN R fun ℓ => destroyN ℓ r, p), tokOne t o, FMap.empty, emp⟩ from rfl,
    one_setThr] at hF₁ e1
  have hstep2 := Step.destroy (M := M) (g := E.part q)
    (σ := (⟨T.lkIns ℓ (R, .free pR), FMap.single t (destroyN ℓ r, p₁), tokOne t o, FMap.empty,
      emp⟩ :
      Cfg A S W F X)) (FMap.val_single_self _ _)
    (TAct.destroy (sem := sem) ℓ R pR hj' (FMap.val_insert_self _ _ _) (join_comm hj))
  have e2 := EStep.mk (D := D ∪ {ℓ} ∪ supp z.1) hF₁ hstep2 (Finset.disjoint_empty_left _)
  rw [one_setThr, Tbl.lkDel_lkIns hl] at e2
  exact ⟨_, Finset.subset_union_left.trans (Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)),
    (Relation.ReflTransGen.single e1).tail e2⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem singleton_ok {a : (thrSigF A F S).Act}
    {κ : (thrSigF A F S).R a → Tree (thrSigF A F S).R X}
    (single : σ.pool = FMap.single t (Tree.node a κ, p))
    (perm : LocalOutcomes.Permitted M sem D (σ.tok.val t) p a) : ¬ LFault M sem D σ := by
  rintro ⟨i, d, r, hi, hf⟩
  rw [single] at hi
  obtain rfl : i = t := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some hi)
  rw [FMap.val_single_self] at hi
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
  exact LocalOutcomes.threadFault_node.mp (LocalOutcomes.thrFault_iff.mp hf) perm

theorem domain_lock (hs : Domain M sem Sp D r p)
    (support : Supports (↑D : Set A) (newlockN R fun ℓ => destroyN ℓ r))
    (precise : Precise sem R) (split : ∃ pc pp, pc ∈ sem R ∧ Join pc pp p) :
    Domain M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) p := by
  refine ⟨support, ?_⟩
  intro E _ B q t T o sub start token fit
  have ok := hs.free E B q t T o sub start token (fits_one_iff.mp fit)
  apply free_iff_no_lFault.mpr
  intro u run
  have init : NDRel E t R r p 2 (B, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q)
      (B, Cfg.one T t r p o, q) := .start (Finset.Subset.refl B)
  obtain ⟨_, _, matched, rel⟩ := nd_isim.reach init run
  cases rel with
  | start _ => exact singleton_ok rfl ⟨precise, split⟩
  | mid _ _ cell _ => exact singleton_ok rfl ⟨R, _, cell⟩
  | done hd eq =>
    intro fault
    apply free_iff_no_lFault.mp ok _ matched
    rw [eq]
    exact fault.mono hd

variable [MulAction (FinPerm A) E.Q] (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hsem : ∀ (π : FinPerm A) (φ : F) (v : Part A W F), v ∈ sem φ → π • v ∈ sem (π • φ))

include hw he hsem in
private theorem disabled_names (hk : Known E D σ q) (hk' : Known E K σ q) (nb : ¬ σ.AtBot) :
    Disabled (sys M sem E) (D, σ, q) ↔ Disabled (sys M sem E) (K, σ, q) :=
  ⟨fun h => (dead_names hw he hsem hk' ⟨nb, h⟩).2, fun h => (dead_names hw he hsem hk ⟨nb, h⟩).2⟩

include hw he hsem in
theorem sreach (hk : Known E D σ q) (hk' : Known E D σ' q)
    (pre : (sys M sem E).SReach (D, σ', q) (K, σ, q)) :
    PoolOrder M sem tests E D σ σ' q := by
  have sub : D ⊆ K := reach_names pre.reach
  refine ⟨PoolLe.of_sreach hw he hsem hk hk' sub pre, ?_⟩
  rintro H _ q' ⟨L, τ, run, live, nb, obs⟩
  obtain ⟨_, tail, _, _, π, fix, rfl⟩ := (more_sim hw he hsem hk.env K).reach (moreRel_one hk sub) run
  obtain ⟨L', matched⟩ := reach_rename he hsem hk' fix (pre.reach.trans tail)
  have known := Known.reach hw run hk
  have known' := Known.reach hw matched hk'
  have flag := disabled_names hw he hsem known known' nb
  exact ⟨L', τ, matched, live, nb, (congrArg (H τ) (propext flag)).mp obs⟩

include hw he hsem in
theorem newlock_destroy (hd : ∀ H ∈ tests, ∀ τ b, H τ b → b)
    (hs : Domain M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : Domain M sem Sp D r p) :
    NoFault.Order M sem tests Sp D (newlockN R fun ℓ => destroyN ℓ r) r p ∧
      NoFault.Order M sem tests Sp D r (newlockN R fun ℓ => destroyN ℓ r) p := by
  constructor
  · refine ⟨hs, hs', ?_⟩
    intro E _ B q t T o sub start token fit
    have free := hs.free E B q t T o sub start token fit
    have k := start.known (hs.supports.mono sub)
    have k' := start.known (hs'.supports.mono sub)
    have init : NDRel E t R r p 2 (B, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q)
        (B, Cfg.one T t r p o, q) := .start (Finset.Subset.refl B)
    refine isim nd_isim (fun _ _ _ rel => rel.same) ?_ init
    rintro n ⟨L, τ, q₁⟩ ⟨L', τ', q₂⟩ run matched rel H hH live nb obs
    obtain ⟨z, fits⟩ := fit_endpoint fit run
    have wait := (LocalOutcomes.dead_iff fits (free_iff_no_lFault.mp free _ run)).mp
      ⟨nb, hd H hH _ _ obs⟩
    cases rel with
    | start _ | mid _ _ _ _ =>
      exact (LocalOutcomes.waits_node.mp (wait.1 t _ _ (FMap.val_single_self _ _))).elim
    | done _ eq =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have known := Known.reach hw run k
      have known' := Known.reach hw matched k'
      have flag := disabled_names hw he hsem known known' nb
      exact ⟨_, _, .refl _, live, nb, (congrArg (H _) (propext flag)).mp obs⟩
  · refine ⟨hs', hs, ?_⟩
    intro E _ B q t T o sub start token fit
    have free := hs.free E B q t T o sub start token (fits_one_iff.mp fit)
    obtain ⟨_, _, steps⟩ := lock_steps (free_iff_no_lFault.mp free _ (.refl _)) (fits_one_iff.mp fit)
    exact sreach hw he hsem (start.known (hs'.supports.mono sub)) (start.known (hs.supports.mono sub)) steps

end SSA.Refinement.NoFault.BridgeProofs

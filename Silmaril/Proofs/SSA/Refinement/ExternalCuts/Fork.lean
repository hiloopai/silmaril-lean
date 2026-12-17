module

public import Silmaril.SSA.Refinement.ExternalCuts.Defs
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawR.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

/-!
# External cuts beside a diverging parent

These lemmas use Neel Krishnaswami's ssa-v2 SC pool and fifth observation.
-/

public section

universe u

namespace SSA.ExternalCuts.Proofs

open Nom Pool SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
  {E : Pool.Env 𝔸 W Fml X} {P Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

private theorem fork_shape {v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {t : 𝔸}
    (hr : (sys M sem E).Reach v w)
    (h : v.2.1.pool = FMap.single t (forkN P Q c (fun _ => ⊥), p)) :
    w.2.1.pool = FMap.single t (forkN P Q c (fun _ => ⊥), p) ∨
      (∃ r, w.2.1.pool.val t = some (⊥, r)) ∧
      (c = ⊥ → ∀ u k r, w.2.1.pool.val u = some (k, r) → k = ⊥) := by
  induction hr with
  | refl => exact .inl h
  | tail _ htr ih =>
    rcases htr with hs | ⟨_, hm⟩
    · obtain ⟨_, hst, _⟩ := hs
      rcases ih with hf | ⟨⟨r, ht⟩, hb⟩
      · dsimp only at hf
        have hm := hst.mem_pool
        rw [hf, FMap.dom_single, Finset.mem_singleton] at hm
        subst hm
        obtain ⟨pc, pp, pp', z, a, T, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
          hst.fork_inv (hf ▸ FMap.val_single_self _ _)
        refine .inr ⟨⟨pp', FMap.val_insert_self _ _ _⟩, ?_⟩
        intro hc u k r hk
        simp only [Cfg.setTok, Cfg.setThr, Cfg.withTbl, hf, FMap.val_insert, FMap.val_single,
          Sum.elim_inl, Sum.elim_inr, hc] at hk
        split_ifs at hk <;> exact (Prod.mk.inj (Option.some.inj hk)).1.symm
      · refine .inr ⟨⟨r, hst.keeps_bot ht⟩, fun hc => ?_⟩
        obtain ⟨k, r', hk⟩ := step_thread hst
        exact (hst.ne_bot hk (hb hc _ _ _ hk)).elim
    · obtain ⟨_, _, hm, _, _⟩ := hm
      rw [hm.pool_eq]
      exact ih

variable [Nominal 𝔸 X]

/-- If both continuations diverge immediately, no external cut is reached. -/
theorem allCuts_fork_bot_bot (test : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop) :
    AllCuts M sem Sp s (forkN (X := X) P Q ⊥ (fun _ => ⊥)) p test := by
  intro E _ D q t T o _ _ _ _ D' σ q' hr u a κ r ht he
  rcases fork_shape (t := t) hr rfl with hf | ⟨_, hb⟩
  · dsimp only at hf
    rw [hf, FMap.val_single] at ht
    split_ifs at ht
    have e := Tree.node_act_inj (Prod.mk.inj (Option.some.inj ht)).1
    rw [← e] at he
    exact he.elim
  · exact (Tree.bot_ne_node _ _ (hb rfl _ _ _ ht).symm).elim

variable [∀ k, Nominal 𝔸 (S.Arg k)]

/-- A safe fork can take a fresh step beside the given environment. -/
theorem fork_progress {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {q : E.Q}
    {r : 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}
    (hG : GoodRev M sem D σ (E.part q)) (ht : σ.pool.val t = some (forkN P Q c r, p)) :
    ∃ D' σ' a pc z, (sys M sem E).step (D, σ, q) (D', σ', q) ∧
      σ'.pool.val a = some (c, pc) ∧ (∃ pp, σ'.pool.val t = some (r a, pp)) ∧
      σ'.lk = σ.lk ∧ FitsAt sem σ' (E.part q) z := by
  obtain ⟨z, hF⟩ := hG.fits
  rcases trichotomy (M := M) hF ht D with hb | hf | hw | ⟨B, N, σ', hs, hd⟩
  · exact (Tree.bot_ne_node _ _ hb.symm).elim
  · exact ((hG.safe _ _ _ ht).not_thrFault (fun _ h => h) hf).elim
  · rcases hw.kind with e | e | ⟨_, e⟩ <;> cases e
  · obtain ⟨z', hF'⟩ := hs.fits hG.fits
    obtain ⟨pc, pp, pp', z₀, a, T', _, _, _, _, _, ha, _, haT, _, _, e⟩ := hs.fork_inv ht
    have hat : a ≠ t := fun eq => ha (eq ▸ hs.mem_pool)
    refine ⟨_, σ', a, pc, z', EStep.mk hF hs hd, ?_, ?_, ?_, hF'⟩
    · rw [e]
      exact (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _)
    · rw [e]
      exact ⟨pp', FMap.val_insert_self _ _ _⟩
    · obtain ⟨_, _, rfl⟩ := haT.fork_inv
      rw [e]
      rfl

/-- A safe fork with a diverging parent cannot exhibit joint deadlock, even
when its child waits forever for a move by the environment. -/
theorem neverStuck_fork_bot
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s (forkN P Q c (fun _ => ⊥)) p) :
    NeverStuck M sem Sp s (forkN P Q c (fun _ => ⊥)) p := by
  rintro E _ D q t T o hD _ ho hF _ rfl q' ⟨D', σ, hr, _, hd⟩
  rcases fork_shape (t := t) hr rfl with hf | ⟨⟨r, ht⟩, _⟩
  · have hG := GoodRev.reach hr (good_one_of_safeDRev hs hD ho hF)
    obtain ⟨_, _, _, _, _, hst, _⟩ := fork_progress hG (hf ▸ FMap.val_single_self _ _)
    exact hd.2 _ (.inl hst)
  · exact hd.1 ⟨t, r, ht⟩

private theorem child_safe
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s (forkN P Q c (fun _ => ⊥)) p)
    {a : 𝔸} (ha : a ∉ s) {pc pp} (hc : pc ∈ sem P) (hj : Join pc pp p) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => sem Q) (insert a s) c pc := by
  obtain ⟨hP, pc', pp', hp', hj', hk⟩ := hs.unfold.fork P Q _ rfl
  rw [hP p pc pc' hc hp' ⟨pp, join_comm hj⟩ ⟨pp', join_comm hj'⟩]
  exact (hk a ha).1.weaken subset_rfl (fun _ _ _ => Set.subset_univ _) (fun _ _ _ => subset_rfl)

/-- At **any** share, a safe acquire/release in the child refines omission on
runs if the parent diverges immediately. Both sides must be safe for the split. -/
theorem leR_fork_acquire_release {ℓ : 𝔸}
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (r : Part 𝔸 W Fml), r ∈ sem φ → π • r ∈ sem (π • φ))
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s
      (forkN P Q (acquireN ℓ (releaseN ℓ c)) (fun _ => ⊥)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp s (forkN P Q c (fun _ => ⊥)) p) :
    LeR M sem Sp s (forkN P Q (acquireN ℓ (releaseN ℓ c)) (fun _ => ⊥))
      (forkN P Q c (fun _ => ⊥)) p := by
  refine LeR.of_leS hSp (LeSRev.fork hW hM hE hI hsem hs hs' ?_ ?_) ?_
  · intro a ha pc pp hp hj
    exact LeSRev.acquire_release (child_safe hs ha hp hj) (child_safe hs' ha hp hj)
  · intro a _ _ _ pp' _ _ _
    exact LeSRev.refl (Machine.safeD_botRev _ _ _ pp')
  · intro E _ D q t T o hD hK ho hF q' hst
    exact (neverStuck_fork_bot hs E D q t T o hD hK ho hF _ rfl q' hst).elim

end SSA.ExternalCuts.Proofs

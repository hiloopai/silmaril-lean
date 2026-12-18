module

public import Silmaril.SSA.StageObservers.Defs
import Silmaril.Proofs.SSA.StageObservers.Peer
import Silmaril.Proofs.SSA.StageObservers.Finite
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms
import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms

/-! Extend Neel Krishnaswami's F0 cutoff proof to a principal that
can remain in the pool. See `docs/ssa/ssa-v2/comparisons/stage-observers.md`. -/

public section

universe u

namespace SSA.Pool.StageObservers
open Nom SepAlg
open scoped Pointwise ProdAlg
open StageForward (Full Compare)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} {t : 𝔸} {s : Full S E}

variable [MulAction (FinPerm 𝔸) E.Q] {A X : Type u} [Nominal 𝔸 A] [Nominal 𝔸 X]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {τ : A → X}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {sd D K : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : Option Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}

namespace Proofs
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0 cfg0_smul)

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem empty_split (σ : Cfg 𝔸 S W Fml Y) : Split σ σ (cfg0 S Y) := by
  refine ⟨rfl, rfl, Mix.empty_right _, Mix.empty_right _, ?_, fun _ _ => rfl, Mix.empty_right _, join_emp _⟩
  intro i hi
  change i ∈ (∅ : Finset 𝔸) ∪ ∅ at hi
  simp at hi

/-- Beyond one positive threshold every width works for every feedback
continuation if a reachable suffix can mark without scheduling the principal. -/
theorem cutoff_of_peers
    (hw : NomSepAlg.W1 𝔸 W) (hp : ∀ k, M.PersAct k) (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (r : Part 𝔸 W Fml), r ∈ sem φ → π • r ∈ sem (π • φ))
    (mono : ∀ K L, K ⊆ L → J K ⊆ J L) (hc : FunSupports (↑sd : Set 𝔸) c)
    (body : ∀ K x r, sd ⊆ K → Supports (↑K : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) →
      (x, r) ∈ J K → ValidRuns M sem (fun L => sumPost Set.univ (J L)) (fun _ => ∅) K (c x) r)
    (sub : sd ⊆ K) (ha : Supports (↑K : Set 𝔸) a) (mem : (a, p) ∈ J K) (st : Start E K T t p tk q)
    (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (path : (sys M sem E).Reach (K, Cfg.one T t (Tree.dagger c a) p tk, q) s)
    (tail : (peers M sem E t).Inf s) :
    ∃ k : ℕ, 0 < k ∧ ∀ n ≥ k, ∀ d : A → Tree (thrSigF 𝔸 Fml S).R Y,
      Infs M sem E K (Cfg.one T t (Tree.cutOff c d n a) p tk) q := by
  let V := E.resume M sem (Tree.go c) (fun _ => False)
  let x : V.Q := (cfg0 S Y, E.part q, q)
  have ar : Supports (↑K : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
    Tree.supports_ret_iff.mpr ha
  have valid := ValidRuns.dagger hw hp he hi hs (Post := fun _ => Set.univ)
    (fun _ _ _ => subset_rfl) hc body sub ar mem
  have ok := (valid.valid hw subset_rfl st (stopOk_empty tk) fit).sound
  have start : Start V K T t p tk x :=
    Start.resume hw hp he hi hs hc.resume sub (fun _ _ _ h => h) st
      (fun π _ => cfg0_smul π) (bigJoin_cfg0 _)
  have fits (r : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) : Fits sem (Cfg.one T t r p tk) (V.part x) := by
    obtain ⟨w, wf⟩ := fit
    exact ⟨w, fitsAt_one_cast wf⟩
  let full := Cfg.one T t (Tree.dagger c a) p tk
  let zero := Cfg.one T t (Tree.ret (Sum.inr a : Y ⊕ A) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) p tk
  have pair : FRelOf sem E (Sound M sem E) (Tree.go c) (K, full, q) (K, zero, x) :=
    ⟨full, prel_singleD16 T t p tk (Tree.rounds_go c 0 a).symm,
      .mk (empty_split full) (bigJoin_cfg0 _) fit subset_rfl (Finset.empty_subset _), subset_rfl,
      fun _ _ => Finset.subset_union_left, ok, Cfg.one_idsD16 T st.id _ _ _⟩
  have lifted := (validRuns_dagger_lift hw hp he hi hs valid).valid hw subset_rfl start (stopOk_empty tk) (fits _)
  obtain ⟨n, _, _, _, pre, paired⟩ := SSA.SC.Pool.loop_prefix_left hw (σ₁ := zero)
    (FMap.val_single_self _ _) pair (fun _ => False) (by unfold zero; rw [Cfg.setThr_oneD16]; exact lifted) path
  unfold zero at pre
  rw [Cfg.setThr_oneD16] at pre
  obtain ⟨_, orig, rfl⟩ := (SSA.SC.Pool.leftOnly_resume E (k' := Tree.go c) (fun _ => False)
    (fun _ => rfl)).reach rfl pre
  have batch := (ValidRuns.rounds hw hp he hi hs mono hc body n sub ar mem).valid
    hw subset_rfl start (stopOk_empty tk) (fits _)
  apply marksAtCutoff_iff.mp
  refine ⟨n, ?_⟩
  let d : A → Tree (thrSigF 𝔸 Fml S).R Y := fun _ => ⊥
  let next := Sum.elim Tree.ret d
  obtain ⟨_, rerun, rfl⟩ := (SSA.SC.Pool.leftOnly_resume E (k := Tree.go c) (k' := next) (fun _ => False)
    (fun _ => rfl)).reach rfl pre
  have suffix := peer_suffix (d' := next) hw paired (batch.reach orig) tail
  let cut := Cfg.one T t (Tree.cutOff c d n a) p tk
  have back : BRel sem E next (K, Cfg.one T t (Tree.rounds c n a) p tk, x) (K, cut, q) :=
    BRel.of_cont (prel_singleD16 T t p tk rfl)
      (.mk (empty_split cut) (bigJoin_cfg0 _) (fits_one_iff.mp fit) subset_rfl (Finset.empty_subset _))
      (Cfg.one_idsD16 T st.id _ _ _)
  exact (resume_merge hw hp).inf back (.of_reach (reach_resume_iff.mp rerun) suffix)

/-- The forward marked clause if some infinite suffix can omit the principal's steps. -/
theorem infs_of_peers
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (st : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (path : (sys M sem E).Reach (K, Cfg.one T t (Tree.dagger c a) p tk, q) s)
    (tail : (peers M sem E t).Inf s) :
    Infs M sem E K (Cfg.one T t (Tree.dagger b (τ a)) p tk) q := by
  refine infs_of_cutoff h cmp sub larger ha mem st fit (marksAtCutoff_iff.mpr ?_)
  exact cutoff_of_peers h.hW h.hM h.hE h.hI h.hsem h.hJ h.hcs h.hc
    (sub.trans larger) (ha.mono (Finset.coe_subset.mpr larger)) (h.hJ D K larger mem) st fit path tail

end Proofs
end SSA.Pool.StageObservers

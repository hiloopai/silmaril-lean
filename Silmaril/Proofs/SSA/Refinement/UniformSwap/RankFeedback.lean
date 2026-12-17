module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankRounds

/-!
# Induction after the first real observer mark

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
The first-mark argument adapts his `Thread/PoolLoopCong4.lean`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Proofs

open Sys.MarkRank.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {p g : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

variable {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

include hW hM hE hI hsem

variable {f f' : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
  {Q₀ : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)}

abbrev gated (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    (f : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y) :=
  sys M sem ((E.resume M sem f fun _ => False).gate fun _ => False)

abbrev GatedState (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) (A : Type u) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)

abbrev unflag {E : Env 𝔸 W Fml Y} (v : GatedState S E A) : Split S E (Y ⊕ A) := (v.1, v.2.1, v.2.2.1)

/-- The first real mark belongs to a common prefix. Only demands
strictly below the initial mark are needed at future resumptions. -/
theorem pass_first (k : Test.{u}) (post : Within (RankPost M sem sd Q₀ f f') k)
    (mono : ∀ D V, D ⊆ V → Q₀ D ⊆ Q₀ V) (exit : ∀ y, f (Sum.inl y) = f' (Sum.inl y))
    {w : GatedState S E A} (flag : w.2.2.2 = false)
    (h : Track M sem E t sd Q₀ f f' (unflag w) s) (yes : Pass (gated M sem E f) (.more k) w) :
    Pass (sys M sem E) (.more k) s := by
  obtain ⟨v₁, v₂, r, m, yes⟩ := yes
  have path := r.trans (Sys.Reach.move m)
  have shared : ∃ v, (gated M sem E f).Reach w v ∧ (gated M sem E f').Reach w v ∧
      v.2.2.2 = true ∧ Pass (gated M sem E f) k v := by
    rcases (gate_agree exit (fun _ => False) (fun _ => False)).reach path with same | ⟨v, l, r, tk, back⟩
    · exact ⟨v₂, path, same, (gate_move_flag m).trans (Bool.or_true _), yes⟩
    · exact ⟨v, l, r, tk.1.resolve_right id, pre k back yes⟩
  obtain ⟨v, l, r, set, ok⟩ := shared
  have sim := gate_sim (M := M) (sem := sem) (E₀ := E.resume M sem f fun _ => False) (fun _ => False)
  obtain ⟨_, lr, rfl⟩ := sim.reach rfl l
  have suffix := (pass_resume k).mp (of_sim sim rfl k ok)
  obtain ⟨j₁, j₂, a₁, mv, a₂⟩ := gate_marked r flag set
  rw [sys_resume] at mv
  have edge : (W3r M sem E f').joined.move j₁ true j₂ := mv.resolve_left (fun no => no.2 rfl)
  have merge := resume_merge (sem := sem) (E := E) (d := f') hW hM
  obtain ⟨z₁, b₁, br₁⟩ := merge.reach h.1 (reach_resume_iff.mp a₁)
  obtain ⟨b, z₂, mark, bit, br₂⟩ := merge.move _ _ _ _ br₁ edge
  obtain rfl := bit rfl
  obtain ⟨z₃, b₂, br₃⟩ := merge.reach br₂ (reach_resume_iff.mp a₂)
  have pair := follow hW mono h (reach_resume_iff.mp lr) ((b₁.trans (Sys.Reach.move mark)).trans b₂) br₃
  exact ⟨z₁, z₂, b₁, mark, pre k b₂ (pass_follow hW hM hE hI hsem k post mono pair suffix)⟩

omit hW hM hE hI hsem

variable {J₀ : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {x : A}
  (H : UnifHypRev M sem J₀ J' sd c c' τ)

include H

/-- Expose sufficiently many rounds of the source before the first
required mark, keeping the whole remaining demand at its successor. -/
theorem first_rounds (k : Test.{u}) (base : sd ⊆ D) (sx : RetSupp S Fml D x) (mem : (x, p) ∈ J₀ D)
    (ht : σ.pool.val t = some (Tree.dagger c x, p)) (kn : Known E D σ q) (good : GoodRev M sem D σ (E.part q))
    (hg : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g)
    (ok : Pass (sys M sem E) (.more k) (D, σ, q)) :
    ∃ n, Pass (gated M sem E (Tree.go c)) (.more k)
      (D, Cfg.one σ.toTbl t (Tree.rounds c n x) p (σ.tok.val t), ((σ.sansD16 t, g, q), false)) := by
  obtain ⟨v, w, reach, mark, tail⟩ := ok
  have ids := Cfg.ids_of_supportsD16 kn.pool
  have fr := split_frelD16 (M := M) (d := Tree.go c) ht good.fits hg ids (Tree.ret (Sum.inr x))
  rw [Tree.go_inr, Cfg.setThr_self ht] at fr
  have safe := Machine.SafeDRev.dagger H.hcs H.hc base sx mem
  obtain ⟨n, pref⟩ := loop_prefixD16 (M := M) H.hW (Q := fun D => sumPost Set.univ (J₀ D))
    (σ₁ := Cfg.one σ.toTbl t (Tree.ret (Sum.inr x)) p (σ.tok.val t))
    (x := (σ.sansD16 t, g, q)) (FMap.val_single_self _ _)
    (goodQ_oneD16 (split_fitsD16 ht good.fits hg _) (Machine.safeD_retRev (Machine.supports_ret_inr.mpr sx) mem))
    (Cfg.one_outD16 _ _ _ _ _) (fr good) safe (fun _ => False) false reach
  obtain ⟨U, ρ, z, b, r, rv⟩ := pref n le_rfl
  rw [Cfg.setThr_oneD16] at r
  obtain ⟨f, _, mv, bit, rw'⟩ := (resume_splitRev H.hW).move _ _ _ _ rv mark
  obtain rfl := bit rfl
  have m := gate_m (M := M) (sem := sem) (d := Tree.go c) (F := fun _ : E.Q => False)
    (ok := fun _ => False) b mv
  rw [Bool.or_true] at m
  have suffix := (pass_resume k).mpr (of_wsim (resume_splitRev H.hW) rw' k tail)
  exact ⟨n, _, _, r, m, of_sim (gate_open (fun _ => False)) rfl k suffix⟩

/-- The mixed loop uses `n` source rounds, then projected feedback. -/
noncomputable abbrev onward (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') :=
  Sum.elim (fun y : Y => Tree.ret y) (fun x => Tree.dagger c' (τ x))

theorem mixed_safe (n : ℕ) (base : sd ⊆ D) (sx : RetSupp S Fml D x) (mem : (x, p) ∈ J₀ D) :
    RunsSafe M sem D (Tree.bind (Tree.bind (Tree.rounds c n x) (Tree.rmap τ)) (Tree.go c')) p := by
  refine Machine.SafeDRev.bind H.hcs'.resume base
    (H.safe_rmap base (safeD_roundsRev H.hcs H.hc n base sx mem)) ?_
  rintro U (y | z) r sub hs hx
  · exact Machine.safeD_retRev (Machine.supports_ret_inl.mp hs) trivial
  · exact Machine.SafeDRev.dagger H.hcs' H.hc' (base.trans sub) (Machine.supports_ret_inr.mp hs) hx

omit H [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [Nominal 𝔸 Fml] [Infinite 𝔸] [DecidableEq 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem onward_eq (n : ℕ) :
    Tree.bind (Tree.bind (Tree.rounds c n x) (Tree.rmap τ)) (Tree.go c') =
      Tree.bind (Tree.rounds c n x) (onward c' τ) := by
  rw [Tree.bind_assoc]
  congr 1
  funext z
  cases z <;> exact Tree.ret_bind _ _

theorem rank_loop (test : RoundRank M sem J₀ sd c c' τ) (k : Test.{u}) :
    Within (RankPost M sem sd (fun D => sumPost Set.univ (J₀ D)) (Tree.go c) (onward c' τ)) k := by
  let P := RankPost M sem sd (fun D => sumPost Set.univ (J₀ D)) (Tree.go c) (onward c' τ)
  have safe D (base : sd ⊆ D) (z : Y ⊕ A) p (hz : (z, p) ∈ sumPost Set.univ (J₀ D)) (hs : supp z ⊆ D) :
      RunsSafe M sem D (Tree.go c z) p := by
    have hx : RetSupp S Fml D z := supports_ret_selfD16 (supports_iff_supp.mpr hs)
    cases z with
    | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.mp hx) trivial
    | inr x => exact Machine.SafeDRev.dagger H.hcs H.hc base (Machine.supports_ret_inr.mp hx) hz
  change Within P k
  induction k with
  | all I ks ih =>
    refine ⟨?_, ih⟩
    intro D base z p hz hs
    refine ⟨safe D base z p hz hs, ?_⟩
    intro E act T t o q start fit pass i
    exact (within_self (ih i) D base z p hz hs).2 E T t o q start fit (pass i)
  | more k ih =>
    refine ⟨?_, ih⟩
    intro D base z p mem hs
    have sx := safe D base z p mem hs
    refine ⟨sx, ?_⟩
    cases z with
    | inl y => exact rank_refl _
    | inr x =>
      have hx : RetSupp S Fml D x := Machine.supports_ret_inr.mp (supports_ret_selfD16 (supports_iff_supp.mpr hs))
      intro E act T t o q start fit yes
      let σ := Cfg.one T t (Tree.dagger c x) p o
      have ht : σ.pool.val t = some (Tree.dagger c x, p) := FMap.val_single_self _ _
      have kn := start.known sx.supports
      have good := good_one_of_safeDRev sx (Finset.Subset.refl D) (stopOk_empty o) (fits_one_iff.mp fit)
      obtain ⟨g, side⟩ := split_sideD16 ht fit
      obtain ⟨n, first⟩ := first_rounds H k base hx mem ht kn good side yes
      -- The mixed loop still has the original source children. Its
      -- rank is bounded by the target using only finite iteration.
      have mid := mixed_safe H n base hx mem
      have push := compose_left H.hW H.hM H.hE H.hI H.hsem (.more k)
        (ranked_rounds H test n (.more k) base hx mem) H.hcs'.resume base mid
      rw [onward_eq, Tree.rounds_go] at push
      rw [onward_eq] at mid
      let b := Tree.bind (Tree.rounds c n x) (onward c' τ)
      have fitB : Fits sem (Cfg.one T t b p o) (E.part q) := fits_one_iff.mp fit
      apply push E T t o q start fitB
      -- After the mark both sides need only a subtest. Their state
      -- before the first feedback handoff can still be shared.
      have goodB := good_one_of_safeDRev mid (Finset.Subset.refl D) (stopOk_empty o) fitB
      have br := split_brelD16 (d := onward c' τ) ht fit side (Finset.Subset.refl D)
        (Cfg.ids_of_supportsD16 kn.pool) (Tree.rounds c n x)
      rw [show σ.setThr t b p = Cfg.one T t b p o from Cfg.setThr_oneD16 _ _ _ _ _ _] at br
      have st := start_split H.hW H.hM H.hE H.hI H.hsem ht kn side H.hcs.resume base
      have head := safeD_roundsRev H.hcs H.hc n base hx mem
      have kept := kept_oneD16 (split_fitsD16 ht fit side _) head
      exact pass_first H.hW H.hM H.hE H.hI H.hsem k ih (sumPost_mono H.hJ) (fun _ => rfl)
        (w := (D, Cfg.one σ.toTbl t (Tree.rounds c n x) p (σ.tok.val t), ((σ.sansD16 t, g, q), false)))
        rfl ⟨br, goodB, start.known mid.supports, st.known head.supports, base, kept⟩ first

theorem ranked_loop (test : RoundRank M sem J₀ sd c c' τ) (k : Test.{u})
    (env : sd ∪ supp x ⊆ D) (mem : (x, p) ∈ J₀ D) :
    RankAt M sem k D (Tree.dagger c x) (Tree.dagger c' (τ x)) p := by
  obtain ⟨base, names⟩ := Finset.union_subset_iff.mp env
  have hx : RetSupp S Fml D x := supports_ret_selfD16 (supports_iff_supp.mpr names)
  exact (within_self (rank_loop H test k) D base (.inr x) p mem
    (ret_names (Machine.supports_ret_inr.mpr hx))).2

end Proofs

end SSA.Pool.UniformSwap

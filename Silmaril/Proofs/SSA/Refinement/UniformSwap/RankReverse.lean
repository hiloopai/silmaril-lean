module

public import Silmaril.SSA.Refinement.UniformSwap.RankReverse.Defs
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankFeedback

/-!
# Lifting a marked prefix back through a many-to-one projection

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
The projection simulation adapts his `Thread/PoolLoopCong4.lean`.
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

variable {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Proofs

open Sys.MarkRank.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {p g : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}

variable {J₀ : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {x : A}

variable (H : UnifHypRev M sem J₀ J' sd c c' τ)

include H

theorem rounds_back (test : RoundBack M sem J₀ sd c c' τ) (n : ℕ) (k : Test.{u})
    (base : sd ⊆ D) (sx : RetSupp S Fml D x) (mem : (x, p) ∈ J₀ D) :
    RankAt M sem k D (Tree.rounds c' n (τ x)) (Tree.bind (Tree.rounds c n x) (Tree.rmap τ)) p := by
  induction n generalizing D x p k with
  | zero =>
    have e : Tree.bind (Tree.rounds c 0 x) (Tree.rmap τ) = Tree.rounds c' 0 (τ x) := Tree.ret_bind _ _
    rw [e]
    exact rank_refl k
  | succ n ih =>
    let d := Sum.elim (fun y : Y => Tree.ret (Sum.inl y)) fun a => Tree.bind (Tree.rounds c n a) (Tree.rmap τ)
    let e := Sum.elim (fun y : Y => Tree.ret (Sum.inl y)) fun a => Tree.rounds c' n (τ a)
    let f := Sum.elim (fun y : Y => Tree.ret (Sum.inl y)) (Tree.rounds c' n)
    have fs : FunSupports (↑sd : Set 𝔸) f := funSupports_round (funSupports_rounds H.hcs' n)
    have es : FunSupports (↑sd : Set 𝔸) e := by
      rintro π hs (y | a)
      · exact Tree.smul_ret π (Sum.inl y)
      · change π • Tree.rounds c' n (τ a) = Tree.rounds c' n (τ (π • a))
        rw [← H.hτs π hs a, (funSupports_rounds H.hcs' n) π hs]
    have post : ∀ j, RankPost M sem sd (fun D => sumPost Set.univ (J₀ D)) e d j := by
      intro j U base' z r hz sup
      have hs : RetSupp S Fml U z := supports_ret_selfD16 (supports_iff_supp.mpr sup)
      cases z with
      | inl y =>
        exact ⟨Machine.safeD_retRev (Machine.supports_ret_inl.mpr (Machine.supports_ret_inl.mp hs)) trivial,
          rank_refl j⟩
      | inr a =>
        have sa := Machine.supports_ret_inr.mp hs
        exact ⟨safe_univ (safeD_roundsRev H.hcs' H.hc' n base' (supports_ret_image H.hτs base' sa)
          (H.hτJ U a r hz)), ih j base' sa hz⟩
    have head := H.hc D x p base sx mem
    have mid : RunsSafe M sem D (Tree.bind (c x) e) p :=
      Machine.SafeDRev.bind es base head fun U z r sub h m => (post k U (base.trans sub) z r m (ret_names h)).1
    have dst := safe_univ (H.safe_rmap base (safeD_roundsRev H.hcs H.hc (n+1) base sx mem))
    rw [Tree.rounds_succ_rmap] at dst ⊢
    have src := safe_univ (safeD_roundsRev H.hcs' H.hc' (n+1) base (supports_ret_image H.hτs base sx)
      (H.hτJ D x p mem))
    have l := compose_left H.hW H.hM H.hE H.hI H.hsem k
      (test k D x p (Finset.union_subset base (ret_names sx)) mem) fs base src
    unfold f at l
    rw [Tree.rmap_bind] at l
    exact rank_trans k l (compose_right H.hW H.hM H.hE H.hI H.hsem k (within_of_all post k)
      (sumPost_mono H.hJ) es base head mid dst)

omit H [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
/-- Keep the unprojected outbox. The observer resumes with the
projected value, so it never has to guess a forgotten name. -/
theorem unproject :
    Sys.Sim (gated M sem E (Tree.go c')) (gated M sem E (onward c' τ))
      (fun u v => v.1 = u.1 ∧ PRel (fun b a => Img τ a b) (fun b a => ImgX τ a b) u.2.1 v.2.1 ∧
        (u.2.2.1 = v.2.2.1 ∧ v.2.2.2 = u.2.2.2) ∧ True) := by
  exact gate_sim_rel (M := M) (sem := sem)
    (E₁ := E.resume M sem (Tree.go c') fun _ => False)
    (E₂ := E.resume M sem (onward c' τ) fun _ => False)
    (ok₁ := fun _ => False) (ok₂ := fun _ => False)
    (Rt := fun b a => Img τ a b) (Rx := fun b a => ImgX τ a b) (Rq₀ := Eq) (I := fun _ => True)
    (fun w v h hne => by
      have eq : w = Tree.bind v (Tree.rmap τ) := h
      subst w
      exact (head_img τ fun e => hne (by rw [e, Tree.bot_bind])).flip)
    (fun _ h => img_bot (Eq.symm h)) (fun _ a h => ⟨τ a, h⟩)
    (fun _ _ h => by subst h; rfl) (fun _ _ _ h => h)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ q₁ _ eq rel _ move => by
      subst eq
      have step := resume_guess (Rs := fun z _ v => v = Tree.go c' z) move (fun _ _ _ _ _ => rfl)
      have mapped := guess_map (Rs' := fun z _ v => v = onward c' τ z) step rel (by
        intro i z w r o v _ hz hv
        rw [hv, show z = Sum.map id τ w from hz]
        cases w <;> rfl)
      exact ⟨q₁, guess_resume mapped (fun _ _ _ _ _ _ h => h), rfl⟩)

theorem target_round : UnifHypRev M sem J' J' sd c' c' id :=
  ⟨H.hW, H.hM, H.hE, H.hI, H.hsem, H.hJ', H.hJ', H.hcs', H.hcs', fun _ _ _ => rfl,
    H.hc', H.hc', fun _ _ _ m => m⟩

theorem onward_support : FunSupports (↑sd : Set 𝔸) (onward c' τ) := by
  rintro π hs (y | a)
  · exact Tree.smul_ret π y
  · change π • Tree.dagger c' (τ a) = Tree.dagger c' (τ (π • a))
    rw [← H.hτs π hs a, H.hcs'.dagger π hs]

theorem loop_back (test : RoundBack M sem J₀ sd c c' τ) (k : Test.{u}) :
    Within (RankPost M sem sd (fun D => sumPost Set.univ (J₀ D)) (onward c' τ) (Tree.go c)) k := by
  let P := RankPost M sem sd (fun D => sumPost Set.univ (J₀ D)) (onward c' τ) (Tree.go c)
  have safe D (base : sd ⊆ D) (z : Y ⊕ A) p (hz : (z, p) ∈ sumPost Set.univ (J₀ D)) (hs : supp z ⊆ D) :
      RunsSafe M sem D (onward c' τ z) p := by
    have hx : RetSupp S Fml D z := supports_ret_selfD16 (supports_iff_supp.mpr hs)
    cases z with
    | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.mp hx) trivial
    | inr x =>
      exact Machine.SafeDRev.dagger H.hcs' H.hc' base
        (supports_ret_image H.hτs base (Machine.supports_ret_inr.mp hx)) (H.hτJ D x p hz)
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
    have sy := safe D base z p mem hs
    refine ⟨sy, ?_⟩
    cases z with
    | inl y => exact rank_refl _
    | inr x =>
      have hx : RetSupp S Fml D x := Machine.supports_ret_inr.mp (supports_ret_selfD16 (supports_iff_supp.mpr hs))
      intro E act T t o q start fit yes
      let σ := Cfg.one T t (Tree.dagger c' (τ x)) p o
      have ht : σ.pool.val t = some (Tree.dagger c' (τ x), p) := FMap.val_single_self _ _
      have kn := start.known sy.supports
      have good := good_one_of_safeDRev sy (Finset.Subset.refl D) (stopOk_empty o) (fits_one_iff.mp fit)
      obtain ⟨g, side⟩ := split_sideD16 ht fit
      obtain ⟨n, first⟩ := first_rounds (target_round H) k base
        (supports_ret_image H.hτs base hx) (H.hτJ D x p mem) ht kn good side yes
      -- Change the batch while the observer still consumes projected entries.
      have sr := start_split H.hW H.hM H.hE H.hI H.hsem ht kn side H.hcs'.resume base
      let peer := (σ.sansD16 t, g, q)
      let env := (E.resume M sem (Tree.go c') fun _ => False).gate fun _ => False
      have st : Start env D σ.toTbl t p (σ.tok.val t) (peer, false) :=
        ⟨sr.env.gate (fun _ _ _ h => h), sr.id, sr.tbl, sr.part, sr.tok,
          fun π f => Prod.ext (sr.state π f) rfl⟩
      have projected := rounds_back H test n (.more k) base hx mem env _ _ _ _ st
        (split_fitsD16 ht fit side _) first
      let w : GatedState S E A := (D, Cfg.one σ.toTbl t (Tree.rounds c n x) p (σ.tok.val t), (peer, false))
      have native := of_sim (unproject (τ := τ) (c' := c')) (y := w)
        ⟨rfl, prel_singleD16 (Rt := fun b a => Img τ a b) _ _ _ _ rfl, ⟨rfl, rfl⟩, trivial⟩ (.more k) projected
      -- Switch to the source continuation only after crossing the mark.
      have head := safeD_roundsRev H.hcs H.hc n base hx mem
      have sx := Machine.SafeDRev.dagger H.hcs H.hc base hx mem
      have dst := good_one_of_safeDRev sx (Finset.Subset.refl D) (stopOk_empty o) (fits_one_iff.mp fit)
      have br := split_brelD16 (d := Tree.go c) ht fit side (Finset.Subset.refl D)
        (Cfg.ids_of_supportsD16 kn.pool) (Tree.rounds c n x)
      rw [Tree.rounds_go, show σ.setThr t (Tree.dagger c x) p = _ from Cfg.setThr_oneD16 _ _ _ _ _ _] at br
      have sn := start_split H.hW H.hM H.hE H.hI H.hsem ht kn side (onward_support H) base
      have kept := kept_oneD16 (split_fitsD16 ht fit side _) head
      exact pass_first H.hW H.hM H.hE H.hI H.hsem k ih (sumPost_mono H.hJ) (fun _ => rfl)
        (w := w) rfl ⟨br, dst, start.known sx.supports, sn.known head.supports, base, kept⟩ native

end Proofs

end SSA.Pool.UniformSwap

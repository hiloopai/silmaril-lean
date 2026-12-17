module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Reserve

/-!
# Projecting the two round observers

Adapted from Krishnaswami’s `PoolLoopCong4`.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

variable (H : Square M sem J J' sd c c' τ)
  (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

include H hB

/-- The projected guessing observer may use the reserve in its
initial names but cannot invent names at a resumption. -/
private theorem named (hF : Invariant sd F) {K : Set (A × Part 𝔸 W Fml)}
    (hk : K = ∅ ∨ K = Allowed J D τ) : (E.loopCD16 M sem K c τ F).Named D := by
  have f : Invariant D F := fun π hπ => hF π fun k hk => hπ k (hB.base hk)
  apply Env.Named.gate _ (fun π hπ (q : Peer S E) hq => f π hπ q.2.2 hq)
  apply (hB.known.env.mono hB.sub).guess H.hW H.hM H.hE H.hI H.hsem _ _ f
  · rintro π hπ (y | b) r u h
    · change u = Tree.ret y at h
      rw [Sum.smul_inl, h, Tree.smul_ret]
      rfl
    · rcases hk with rfl | rfl
      · obtain ⟨_, _, no, _⟩ := h
        exact no.elim
      obtain ⟨x, rfl, ⟨mem, names⟩, rfl⟩ := h
      have hs : ∀ k ∈ sd, π k = k := fun k hk => hπ k (hB.base hk)
      have eq := (H.hτs π hs x).symm
      rw [Sum.smul_inr]
      refine ⟨π • x, eq, ⟨H.stable π hs x r mem, ?_⟩, H.hcs.dagger π hs x⟩
      change supp (π • x) ⊆ D ∪ supp (τ (π • x)) ∪ supp (π • r)
      rw [eq, supp_smul, supp_smul, supp_smul, ← FinPerm.map_eq_of_fixes hπ, ← Finset.map_union,
        ← Finset.map_union]
      exact Finset.map_subset_map.mpr names
  · rintro (y | b) r u h s hs hz hr
    · change u = Tree.ret y at h
      subst u
      exact supports_ret_selfD16 fun π hπ => Sum.inl.inj ((supports_iff_supp.mpr hz) π hπ)
    · rcases hk with rfl | rfl
      · obtain ⟨_, _, no, _⟩ := h
        exact no.elim
      obtain ⟨x, rfl, ⟨_, names⟩, rfl⟩ := h
      have hv : supp (τ x) ⊆ s := supp_subset fun π hπ => Sum.inr.inj ((supports_iff_supp.mpr hz) π hπ)
      exact H.hcs.dagger.apply_of (hB.base.trans hs)
        (supports_iff_supp.mpr (names.trans (Finset.union_subset (Finset.union_subset hs hv) hr)))

omit H hB [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
/-- Keep the relation on the entire pool, including the outbox. -/
theorem project_sim (K : Set (A × Part 𝔸 W Fml)) :
    Sys.Sim (sys M sem (Choose M sem E K c τ F)) (sys M sem (E.loopCD16 M sem K c τ F))
      (fun u v => v.1 = u.1 ∧ PRel (Img τ) (ImgX τ) u.2.1 v.2.1 ∧
        (u.2.2.1 = v.2.2.1 ∧ v.2.2.2 = u.2.2.2) ∧ True) := by
  exact gate_sim_rel (M := M) (sem := sem)
    (E₁ := E.guess M sem (fun z => GoesD16 K c τ (Sum.map id τ z)) F)
    (E₂ := E.guess M sem (GoesD16 K c τ) F) (ok₁ := AtEnd F) (ok₂ := AtEnd F)
    (Rt := Img τ) (Rx := ImgX τ) (Rq₀ := Eq) (I := fun _ => True)
    (fun c₁ c₂ h hne => by rw [show c₂ = Tree.bind c₁ (Tree.rmap τ) from h]; exact head_img τ hne)
    (fun c₂ h => by rw [show c₂ = Tree.bind ⊥ (Tree.rmap τ) from h, Tree.bot_bind])
    (fun z a' h => by
      cases z with
      | inl y => cases h
      | inr x => exact ⟨x, rfl⟩)
    (fun _ _ h => congrArg (fun x : Peer S E => x.2.1) h.symm)
    (fun _ _ h hq => h ▸ hq)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ q₁ _ hq hl _ hm => by
      subst hq
      refine ⟨q₁, guess_map hm hl (fun _ z z' _ _ _ _ hx hw => ?_), rfl⟩
      rw [show z' = Sum.map id τ z from hx]
      exact hw)

/-- Both the guessing observer and the observer that never resumes
a backedge can test a projected batch for termination. -/
theorem project_pool (hF : Invariant sd F)
    (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ)
    {K : Set (A × Part 𝔸 W Fml)} (hk : K = ∅ ∨ K = Allowed J D τ) :
    PoolLe M sem (E.loopCD16 M sem K c τ F) D
      (Cfg.one σ.toTbl t (Tree.bind (Tree.rounds c m a) (Tree.rmap τ)) p (σ.tok.val t))
      (Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t)) ((σ.sansD16 t, g₁, q), false) := by
  have le := LeRev.rounds_unif H.toUnifHypRev H.round m hB.base hB.supL hB.memL
  rw [show τ a = b from hB.eq] at le
  have second := LeRev.poolLe (E := E.loopCD16 M sem K c τ F) H.hW H.hM H.hE H.hI H.hsem le
    (Finset.Subset.refl D) (σ := Cfg.one σ.toTbl t _ p (σ.tok.val t))
    (t := t) (FMap.val_single_self _ _) (q := ((σ.sansD16 t, g₁, q), false))
    ⟨named H hB hF hk, hB.sup_one le.safe.supports, fun π hπ => Prod.ext (hB.sup_state side π hπ) rfl⟩
    (good_one_of_safeDRev le.safe (Finset.Subset.refl D) (stopOk_empty _)
      (split_fitsD16 hB.thr hB.good.fits side _))
  rw [Cfg.setThr_oneD16] at second
  exact second

/-- Once both observers can choose only supported continuations,
map the feedback label and apply the equation for finitely many rounds. -/
private theorem project (hF : Invariant sd F)
    (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) :
    Sys.XLe (sys M sem (Choose M sem E (Allowed J D τ) c τ F))
      (sys M sem (E.loopCD16 M sem (Allowed J D τ) c τ F))
      (here E D σ t (Tree.rounds c m a) p g₁ q) (here E D σ t (Tree.rounds c' m b) p g₁ q) := by
  let K := Allowed J D τ
  have sim := project_sim (M := M) (sem := sem) (E := E) (c := c) (τ := τ) (F := F) K
  have first := Sys.XLe.of_sim sim (fun _ _ h => Prod.ext h.2.2.1.1.symm h.2.2.1.2)
    (u := here E D σ t (Tree.rounds c m a) p g₁ q)
    (v := here E D σ t (Tree.bind (Tree.rounds c m a) (Tree.rmap τ)) p g₁ q)
    ⟨rfl, prel_singleD16 _ _ _ _ rfl, ⟨rfl, rfl⟩, trivial⟩
  exact first.trans (project_pool H hB hF side m (.inr rfl)).xleD16

theorem project_win (hF : Invariant sd F)
    (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ)
    (h : Goal F (sys M sem (Choose M sem E (Allowed J D τ) c τ F)) (here E D σ t (Tree.rounds c m a) p g₁ q)) :
    Goal F (sys M sem (E.loop M sem c' F)) (here E D σ t (Tree.rounds c' m b) p g₁ q) ∨
      ∃ v acc w, (sys M sem (E.loop M sem c' F)).Reach (here E D σ t (Tree.rounds c' m b) p g₁ q) v ∧
          (sys M sem (E.loopCD16 M sem (Allowed J D τ) c τ F)).move v acc w ∧
          Take E (GoesD16 (Allowed J D τ) c τ) (AtEnd F) v acc w ∧
          (KeptRev M sem t (fun _ => ∅) w.1 w.2.1 w.2.2.1.2.1 → Goal F (sys M sem (E.loop M sem c' F)) w) := by
  let Rs := GoesD16 (Allowed J D τ) c τ
  have cmp := project H hB hF side m
  have hA := guess_agree (M := M) (sem := sem) (E := E) (Rs := Rs) (d := Tree.go c')
    (fun _ _ _ h => h) F (AtEnd F)
  rcases Win.agree hA (goal_transfer cmp h) with same | ⟨v, i, w, pre, move, take, rest⟩
  · exact .inl same
  · refine .inr ⟨v, i, w, pre, move, take, fun gone => ?_⟩
    have sim := guess_sim_goneD16 (M := M) (sem := sem) (E := E) (Rs := Rs) (d := Tree.go c')
      (fun _ _ _ h => h) F (AtEnd F) t
    exact goal_transfer (Sys.XLe.of_sim sim (fun _ _ he => congrArg (·.2.2) he.1) ⟨rfl, gone⟩) rest

theorem transfer (fresh : NoIsolation M sem J sd c τ) (hF : Invariant sd F)
    (mode : (F = fun _ => False) ∨ Halted E F)
    (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ)
    (win : Goal F (sys M sem (E.loop M sem c F)) (here E D σ t (Tree.rounds c m a) p g₁ q)) :
    ∃ U : Finset 𝔸, D ⊆ U ∧
      (Goal F (sys M sem (E.loop M sem c' F)) (here E U σ t (Tree.rounds c' m b) p g₁ q) ∨
        ∃ v acc w, (sys M sem (E.loop M sem c' F)).Reach (here E U σ t (Tree.rounds c' m b) p g₁ q) v ∧
          (sys M sem (E.loopCD16 M sem (Allowed J U τ) c τ F)).move v acc w ∧
          Take E (GoesD16 (Allowed J U τ) c τ) (AtEnd F) v acc w ∧
          (KeptRev M sem t (fun _ => ∅) w.1 w.2.1 w.2.2.1.2.1 → Goal F (sys M sem (E.loop M sem c' F)) w)) := by
  obtain ⟨U, sub, h⟩ := reserve H fresh hB hF mode side m win
  exact ⟨U, sub, project_win H (grow H hB sub) hF side m h⟩

end Proofs

end SSA.Pool.UniformSwap

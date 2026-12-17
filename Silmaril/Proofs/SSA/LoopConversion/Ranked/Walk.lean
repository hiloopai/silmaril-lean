module

public import Silmaril.SSA.Refinement.UniformSwap.RankSquare.Thms
public import Silmaril.Proofs.SSA.LoopConversion.Divergence.Interaction

/-!
# Mark tests at threaded feedback

Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/Thread/PoolReplace.lean`
and `PoolSync.lean`, and Silmaril's well-founded mark tests in
`Refinement.UniformSwap`. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.LoopConversion.Ranked.Proofs
universe u
open Nom Pool Pool.UniformSwap SepAlg Sys.MarkRank Divergence.Proofs
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {σ σ' : Cfg A S W F X} {t : A}
variable {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q} {p : Part A W F}
  {Y : Type u} [Nominal A Y]
  {J : Finset A → Set (Y × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {a : Y}

variable {ρ : Cfg A S W F (X ⊕ Y)}

variable (H : UnifHyp M sem J J sd c c id) {d : Y → Tree (thrSigF A F S).R X}
    (ord : ∀ n D a p, sd ⊆ D →
      Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
      ∀ k, RankAt M sem k D (Tree.cutOff c d n a) (d a) p)

-- The joined and split systems differ only in unmarked transitions.
private theorem beside {Z : Type u} (W : Sys3 Z) (k : Test.{u}) (s : Z) :
    Pass W.joined k s ↔ Pass (W.apart fun _ => False) k s := by
  induction k generalizing s with
  | all _ _ ih => exact forall_congr' fun i => ih i s
  | more _ ih =>
    constructor
    · rintro ⟨v, w, r, m, ok⟩
      exact ⟨v, w, Sys3.reach_apart_iff.mpr r, .inr m, (ih w).mp ok⟩
    · rintro ⟨v, w, r, m, ok⟩
      exact ⟨v, w, Sys3.reach_apart_iff.mp r, m.resolve_left (fun no => no.2 rfl), (ih w).mpr ok⟩

include H in
private theorem replace {v w : Tree (thrSigF A F S).R X} {k : Test.{u}}
    (le : RankAt M sem k D v w p) (ht : σ.pool.val t = some (w, p))
    (hk : Known E D σ q) (hg : Good M sem D (σ.setThr t v p) (E.part q)) (fit : Fits sem σ (E.part q)) :
    Pass (sys M sem E) k (D, σ.setThr t v p, q) → Pass (sys M sem E) k (D, σ, q) := by
  obtain ⟨g, side, one, split⟩ := replace_start ht fit
  obtain ⟨tid, _, hp⟩ := Cfg.supports_thr hk.pool ht
  let other := ((σ.dropThr t).dropTok t).withTbl Tbl.nil
  let x := (other, g, q)
  have hs : Supports (↑D : Set A) other :=
    Cfg.supports_withTbl (Cfg.supports_dropTok (Cfg.supports_dropThr hk.pool tid) tid) Tbl.supports_nil
  have gs := Cfg.supports_prod hs (supports_iff_supp.mpr (hk.env.supp_part subset_rfl hk.state)) side
  let obs := E.beside M sem fun _ => False
  have start : Start obs D σ.toTbl t p (σ.tok.val t) x :=
    ⟨hk.env.beside H.hW H.hM H.hE H.hI H.hsem (fun _ _ _ h => h), tid, Cfg.supports_tbl hk.pool,
      hp, fun _ h => (Cfg.supports_tok hk.pool h).2, supports_pair hs (supports_pair gs hk.state)⟩
  have rel (u) : JRel sem E (D, σ.setThr t u p, q) (D, Cfg.one σ.toTbl t u p (σ.tok.val t), x) :=
    .mk (split u).1 side (split u).2 subset_rfl (Cfg.ids_subset hs)
  intro yes
  have left := below_of_sim (split_sim H.hW) ⟨rel v, rfl, hg⟩ k yes
  have cmp := le obs _ _ _ _ start (fits_one_iff.mp one)
  dsimp only [obs] at cmp
  rw [sys_beside] at cmp
  have right := below_of_sim (merge_sim H.hW H.hM) (rel w) k ((beside _ k _).mpr (cmp ((beside _ k _).mp left)))
  rwa [Cfg.setThr_self ht] at right

variable (cmp : ∀ n D a p, sd ⊆ D →
    Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
    Le M sem D (Tree.cutOff c d n a) (d a) p)

include H ord cmp

/-- At a family of tests use the same pair of pools for every member.
For a successor demand follow the finite prefix to a real observer mark.
At each exposed backedge the unfolding compares at the whole current
test. After the mark the induction hypothesis applies to the smaller test. -/
private theorem follow (k : Test.{u}) (sub : sd ⊆ D)
    (h : Sync M sem (Tree.dagger c) d t J D ρ σ σ' (E.part q))
    (hk : Known E D σ q) (hk' : Known E D σ' q) (hg : Good M sem D σ' (E.part q))
    (yes : Pass (sys M sem E) k (D, σ, q)) : Pass (sys M sem E) k (D, σ', q) := by
  induction k generalizing D ρ σ σ' q with
  | all _ _ ih => exact fun i => ih i sub h hk hk' hg (yes i)
  | more k ih =>
    obtain ⟨⟨U, v, r⟩, w, path, mark, next⟩ := yes
    refine walk H cmp (P := Pass (sys M sem E) (.more k)) (fun path => pass_of_reach _ path)
      ?_ path ?_ sub h hk hk' hg
    · intro n V a p base ent inv peer z ht kn good
      have le := cmp n V a p base ent inv
      exact replace H (ord n V a p base ent inv _) ht kn (good.setThr ht le.safe subset_rfl (stopOk_empty _))
        good.fits
    intro _ peer base both kn kn' good
    have kn₁ := Known.move kn mark
    cases mark with
    | mk hf he hm hf' hd =>
      obtain ⟨_, _, hm', hs', _⟩ := both.move H.hJ hm hf'
      have he' := EMove.mk (part := E.part) (mv := fun q B N l q' => E.move q B N l true q')
        (both.right.fitsAt_iff.mpr (both.left.fitsAt_iff.mp hf)) he hm'
        (hs'.right.fits_iff.mpr (hs'.left.fits_iff.mp hf')) hd
      refine ⟨_, _, .refl _, he', ?_⟩
      exact ih ((base.trans Finset.subset_union_left).trans Finset.subset_union_left)
        (hs'.mono H.hJ (Finset.subset_union_left.trans Finset.subset_union_left))
        kn₁ (Known.move (M := M) kn' he') (EMove.good he' good) next

theorem demands (base : sd ⊆ D)
    (ent : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (mem : (a, p) ∈ J D)
    (k : Test.{u}) : RankAt M sem k D (Tree.dagger c a) (d a) p := by
  intro E _ U t o q hs fit yes
  obtain ⟨_, sync, kn, kn', good⟩ := begin_walk H cmp base ent mem hs fit
  exact follow H ord cmp k base sync kn kn' good yes

end SSA.LoopConversion.Ranked.Proofs

module

public import Silmaril.SSA.Refinement.Observations.Defs
public import Silmaril.Proofs.SSA.Refinement.Observations.Completion
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms

/-! New proofs for Neel Krishnaswami’s *ssa-v2*, `notes/concurrent/refinement.md` §4.5(ii).
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Observations.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {σ : Cfg A S W F X} {T : Tbl A W F} {t : A} {o : Option F} {x : X}

private abbrev State (S : ActSig.{u}) (E : Pool.Env A W F X) :=
  Finset A × Cfg A S W F X × E.Q

-- Before return, replay moves exactly. After return, carry a permutation
-- fixing the original start and a finite set of extra known names.
private inductive Replay (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    [MulAction (FinPerm A) E.Q] (D : Finset A) (t : A) (x : X)
    (c : Tree (thrSigF A F S).R X) (p : Part A W F) (o : Option F) :
    State S E → State S E → Prop
  | before {B T q} : D ⊆ B → Known E B (Cfg.one (S := S) T t (Tree.ret x) p o) q →
      Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q) →
      Replay sem E D t x c p o (B, Cfg.one T t (Tree.ret x) p o, q) (B, Cfg.one T t c p o, q)
  | after {B u v} : MoreRel E D B u v → Replay sem E D t x c p o u v

variable (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hW hE hsem in
private theorem replay_move (he : E.Named D) {u v u' : State S E} {b : Bool}
    (rel : Replay sem E D t x c p o u v) (hm : (sys M sem E).move u b u') :
    ∃ b' v', (sys M sem E).move v b' v' ∧ (b = true → b' = true) ∧
      Replay sem E D t x c p o u' v' := by
  cases rel with
  | before sub known _ =>
    obtain ⟨B', τ, q'⟩ := u'
    obtain ⟨_, rfl, fit, mv⟩ := copy_move hm c
    exact ⟨b, _, mv, id, .before (sub.trans (reach_names (.move hm))) (Known.move known hm) fit⟩
  | after h =>
    obtain ⟨b', v', mv, mark, rel'⟩ := (more_sim hW hE hsem he _).move _ _ _ _ h hm
    exact ⟨b', v', mv, mark, .after rel'⟩

include hW hE hsem in
private theorem replay_step (he : E.Named D) (hd : s ⊆ D) (ho : StopOk sem Sp o)
    (sep : Separates tests) (h : Order M sem tests Sp s c (Tree.ret x) p)
    {u v u' : State S E} (rel : Replay sem E D t x c p o u v) (hs : (sys M sem E).step u u') :
    ∃ v', (sys M sem E).Reach v v' ∧ Replay sem E D t x c p o u' v' := by
  cases rel with
  | @before B T q sub known fit =>
    have k := Known.step hW known hs
    obtain ⟨z, hz, rfl⟩ := return_step hs
    have suppz := Cfg.supports_prod known.pool
      (supports_iff_supp.mpr (known.env.supp_part (Finset.Subset.refl _) known.state)) hz.prod
    have sz : supp z.1 ⊆ B := supports_iff_supp.mp (fun π hπ => congrArg Prod.fst (suppz π hπ))
    rw [Finset.union_eq_left.mpr sz] at k ⊢
    obtain ⟨B', done⟩ := finish sep h (hd.trans sub) known.start ho (fits_one_iff.mp fit) .refl
    have grows : B ⊆ B' := reach_names done.reach
    have rel' := moreRel_one k grows
    obtain ⟨_, _, π, fix, eq⟩ := rel'
    exact ⟨_, done.reach, .after (B := B') ⟨sub, k, π, fun a ha => fix a (sub ha), eq⟩⟩
  | after r =>
    obtain ⟨v', hs', r'⟩ := (more_sim hW hE hsem he _).step _ _ _ r hs
    exact ⟨v', .step hs', .after r'⟩

include hW hE hsem in
private theorem reverse_pool (sep : Separates tests) (h : Order M sem tests Sp s c (Tree.ret x) p)
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one (S := S) T t (Tree.ret x) p o) (E.part q)) :
    PoolLe M sem E D (Cfg.one T t (Tree.ret x) p o) (Cfg.one T t c p o) q := by
  let R := Replay sem E D t x c p o
  have start : R (D, Cfg.one T t (Tree.ret x) p o, q) (D, Cfg.one T t c p o, q) :=
    .before (Finset.Subset.refl _) (hk.known (h.base.safe'.supports.mono hd)) hf
  have k := hk.known (h.base.safe.supports.mono hd)
  have reach : ∀ u v u', R u v → (sys M sem E).Reach u u' →
      ∃ v', (sys M sem E).Reach v v' ∧ R u' v' := by
    intro u v u'
    apply Sys.reach_of
    rintro _ _ _ rel (hs | ⟨_, hm⟩)
    · exact replay_step hW hE hsem hk.env hd ho sep h rel hs
    · obtain ⟨_, _, mv, _, rel'⟩ := replay_move hW hE hsem hk.env rel hm
      exact ⟨_, .move mv, rel'⟩
  -- Undo the permutation on the entire run from the original named start.
  have endpoint : ∀ B τ q', (sys M sem E).Reach (D, Cfg.one T t (Tree.ret x) p o, q) (B, τ, q') →
      ∃ B' τ', (sys M sem E).Reach (D, Cfg.one T t c p o, q) (B', τ', q') ∧
        (τ.pool.dom = ∅ → τ' = τ) := by
    intro B τ q' hr
    obtain ⟨_, hr', r⟩ := reach _ _ _ start hr
    cases r with
    | before _ _ _ => exact ⟨_, _, hr', fun e => (Finset.singleton_ne_empty t e).elim⟩
    | after rr =>
      obtain ⟨_, _, π, fix, rfl⟩ := rr
      obtain ⟨_, hr''⟩ := reach_rename hE hsem k fix hr'
      exact ⟨_, _, hr'', fun _ => rfl⟩
  refine ⟨?_, ?_, fun _ hv => (return_no_div hf hv).elim, ?_⟩
  · rintro τ q' ⟨he, B, hr⟩
    obtain ⟨B', τ', run, eq⟩ := endpoint B τ q' hr
    exact ⟨he, B', eq he ▸ run⟩
  · rintro q' ⟨B, τ, hr⟩
    obtain ⟨B', τ', run, _⟩ := endpoint B τ q' hr
    exact ⟨B', τ', run⟩
  · intro hi
    refine Sys.inf_of reach ?_ start hi
    intro _ v _ r hm
    obtain ⟨_, v', mv, mark, rel⟩ := replay_move hW hE hsem hk.env r hm
    exact ⟨v, v', .refl _, mark rfl ▸ mv, rel⟩

include hW hE hsem in
theorem return_rigid (sep : Separates tests) (h : Order M sem tests Sp s c (Tree.ret x) p) :
    Order M sem tests Sp s (Tree.ret x) c p := by
  refine ⟨⟨h.base.safe', h.base.safe, showsLeS_iff.mpr ?_⟩, ?_⟩
  · intro E _ D q t T o hd hk ho hf
    exact reverse_pool hW hE hsem sep h hd hk ho hf
  · intro E _ D q t T o _ _ _ hf P hP q' hx
    exact (return_no_test hf sep hP hx).elim

end SSA.Refinement.Observations.Proofs

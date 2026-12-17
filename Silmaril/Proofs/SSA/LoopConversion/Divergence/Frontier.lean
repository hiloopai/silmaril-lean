module

public import Silmaril.SSA.LoopConversion.Divergence.Defs
public import Silmaril.Proofs.SSA.LoopConversion.Divergence.Interaction

/-!
# Synchronization until a live backedge

Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/Thread/PoolSync.lean`.
Retain the finite path of the common shadow. It witnesses a right
return before a further observer move whenever two continuations
cannot simulate one another. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.LoopConversion.Divergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}
variable {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q q' : E.Q} {p : Part A W F}
  {Y : Type u} [Nominal A Y]
  {J : Finset A → Set (Y × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {a : Y}

variable {l r : Y → Tree (thrSigF A F S).R X} {ρ : Cfg A S W F (X ⊕ Y)}

omit [MulAction (FinPerm A) E.Q] in
theorem no_feedback_of_leftPost {U : Tbl A W F} {o : Option F} {n : ℕ}
    (ok : M.SafeD sem leftPost (fun _ => ∅) D (Tree.rounds c n a) p)
    (fit : Fits sem (Cfg.one U t (Tree.rounds c n a) p o) (E.part q)) :
    ¬ LiveFeedback M sem c E D U t a p o q n := by
  rintro ⟨V, σ, b, y, w, path, back, _⟩
  let d := Tree.rounds c n a
  have init : Kept M sem t leftPost D (Cfg.one U t d p o) (E.part q) := by
    refine ⟨⟨fit, ?_⟩, fun _ _ _ h => by cases h⟩
    intro s v r hs
    change (FMap.single t (d, p)).val s = _ at hs
    by_cases eq : s = t
    · subst s
      rw [FMap.val_single_self] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact ok.conseq (fun _ _ h => ⟨rfl, h⟩) (fun _ => Set.empty_subset _)
    rw [FMap.val_single_of_ne eq] at hs
    cases hs
  have final := Kept.reach (Q := leftPost) (fun _ _ _ => subset_rfl) path init
  obtain ⟨_, z, eq⟩ := (final.good.safe t _ _ back).unfold.ret _ rfl
  cases eq

private inductive Traced (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] (origin : St S (roundObserver Y E))
    (l r : Y → Tree (thrSigF A F S).R X) (t : A) (J : Finset A → Set (Y × Part A W F))
    (done : Prop) : St S E → St S E → Prop where
  | mk {D : Finset A} {ρ : Cfg A S W F (X ⊕ Y)} {σ σ' : Cfg A S W F X} {q : E.Q}
    (hs : Sync M sem l r t J D ρ σ σ' (E.part q)) (hk : Known E D σ q)
    (hr : (sys M sem (roundObserver Y E)).Reach origin (D, ρ, q))
    (hb : done ↔ ∃ z p, ρ.pool.val t = some (Tree.ret (Sum.inr z), p)) :
    Traced M sem E origin l r t J done (D, σ, q) (D, σ', q)

variable {origin : Finset A × Cfg A S W F (X ⊕ Y) × E.Q}

private theorem traced_until (hw : NomSepAlg.W1 A W) (mono : ∀ D U, D ⊆ U → J D ⊆ J U) :
    (sys M sem E).Until (sys M sem E) (Traced M sem E origin l r t J False)
      (Traced M sem E origin l r t J True) where
  step := by
    rintro _ _ _ ⟨hs, hk, path, hno⟩ step
    have hk' := hk.step hw step
    have guard : ∀ z p, _ ≠ some (Tree.ret (Sum.inr z), p) := fun z p e => hno.2 ⟨z, p, e⟩
    cases step with
    | mk hf st disj =>
      obtain ⟨ρ, sh, left⟩ := st.rel hs.left.flip (fun a b p ha hb hn => by
        obtain ⟨a', ha', eq⟩ := hs.left.thr hb
        obtain rfl : a = a' := (Prod.mk.inj (Option.some.inj (ha.symm.trans ha'))).1
        rw [show a = Tree.bind b (Sum.elim Tree.ret l) from eq] at hn ⊢
        exact (head_bnd l (fun e => hn (by rw [e, Tree.bot_bind])) (hs.ne_inr guard hb)).flip)
      obtain ⟨σ', st', right⟩ := sh.rel hs.right (fun b a p hb ha hn => by
        obtain ⟨a', ha', eq⟩ := hs.right.thr hb
        obtain rfl : a = a' := (Prod.mk.inj (Option.some.inj (ha.symm.trans ha'))).1
        rw [show a = Tree.bind b (Sum.elim Tree.ret r) from eq]
        exact head_bnd r hn (hs.ne_inr guard hb))
      have hf₀ := hs.left.fitsAt_iff.mp hf
      have visit := path.trans (.step (.mk hf₀ sh disj))
      have fresh := disj.mono_right Finset.subset_union_left
      have both := Sync.mk (hs.shadow.step (syncPost_mono mono) sh fresh) left.flip right (hs.good.step st fresh)
      refine ⟨_, EStep.mk (hs.right.fitsAt hf₀) st' disj, ?_⟩
      by_cases back : ∃ z p, ρ.pool.val t = some (Tree.ret (Sum.inr z), p)
      · exact .inr (.mk (both.mono mono Finset.subset_union_left) hk' visit (iff_of_true trivial back))
      · exact .inl (.mk (both.mono mono Finset.subset_union_left) hk' visit (iff_of_false id back))
  move := by
    rintro _ _ b _ ⟨hs, hk, path, hno⟩ mv
    have hk' := hk.move mv
    cases mv with
    | mk hf he hm hfit disj =>
      obtain ⟨_, _, hm₀, left, hl⟩ := hm.rel hs.left.flip
      obtain ⟨_, _, hm', right, hl'⟩ := hm₀.rel hs.right
      obtain rfl := lrel_inl hl hl'
      have hf₀ := hs.left.fitsAt_iff.mp hf
      have fit := left.fits_iff.mpr hfit
      have visit := path.trans (.move (b := b) (.mk hf₀ ⟨_, he, hl⟩ hm₀ fit disj))
      have both := Sync.mk (hs.shadow.move (syncPost_mono mono) hm₀ fit) left.flip right (hs.good.move hm hfit)
      refine ⟨b, _, EMove.mk (hs.right.fitsAt hf₀) he hm' (right.fits_iff.mpr fit) disj,
        fun e => e, .inl (.mk (both.mono mono (Finset.subset_union_left.trans Finset.subset_union_left))
          hk' visit ?_)⟩
      rw [hm₀.ids.1]
      exact hno
  bot := by
    rintro _ _ ⟨hs, _, _, hno⟩ bot
    exact hs.atBot (fun z p e => hno.2 ⟨z, p, e⟩) bot

private def Rest (q : E.Q) : Prop := ∀ B N l b s, ¬ E.move q B N l b s

omit [MulAction (FinPerm A) E.Q] [Nominal A X] [∀ k, Nominal A (S.Arg k)] in
private theorem steps_only {u v : St S E} (hr : (sys M sem E).Reach u v)
    (no : Rest (E := E) u.2.2) : (sys M sem E).SReach u v ∧ v.2.2 = u.2.2 := by
  induction hr with
  | refl => exact ⟨.refl, rfl⟩
  | tail _ he ih =>
    obtain ⟨prev, eq⟩ := ih
    rcases he with st | ⟨_, mv⟩
    · cases st
      exact ⟨prev.tail (by constructor <;> assumption), eq⟩
    cases mv with
    | mk _ he _ _ _ => exact ((eq.symm ▸ no) _ _ _ _ _ he).elim

variable {U : Tbl A W F} {o : Option F} {n : ℕ}

private theorem begin_trace (H : UnifHyp M sem J J sd c c id) (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (hs : Start E D U t p o q)
    (safe : SafeRet M sem D (Tree.cutOff c l n a) p)
    (fit : Fits sem (Cfg.one U t (Tree.cutOff c l n a) p o) (E.part q)) :
    let tr := Traced M sem E (D, Cfg.one U t (Tree.rounds c n a) p o, q) l r t J
    let x := (D, Cfg.one U t (Tree.cutOff c l n a) p o, q)
    let y := (D, Cfg.one U t (Tree.cutOff c r n a) p o, q)
    tr False x y ∨ tr True x y := by
  have h := Sync.one (d := l) (d' := r) (safeD_rounds H.hcs H.hc n hsd ha hj)
    safe (stopOk_empty o) fit
  let ρ := Cfg.one U t (Tree.rounds c n a) p o
  have sync : Sync M sem l r t J D ρ (Cfg.one U t (Tree.cutOff c l n a) p o)
      (Cfg.one U t (Tree.cutOff c r n a) p o) (E.part q) := by
    refine ⟨⟨h.shadow.fits, fun s w p hw => ?_⟩, h.left, h.right, h.good⟩
    exact (h.shadow.safe s w p hw).conseq
      (fun _ _ hx z he => ⟨(hx z he).1, (hx z he).2.2.2⟩) (fun _ => subset_rfl)
  by_cases back : ∃ z w, ρ.pool.val t = some (Tree.ret (Sum.inr z), w)
  · exact .inr (.mk sync (hs.known safe.supports) (.refl _) (iff_of_true trivial back))
  · exact .inl (.mk sync (hs.known safe.supports) (.refl _) (iff_of_false id back))

private theorem stops {x y : St S E}
    (done : Traced M sem E (D, Cfg.one U t (Tree.rounds c n a) p o, q) l r t J True x y)
    (no : ¬ LiveFeedback M sem c E D U t a p o q n) : Rest (E := E) x.2.2 := by
  obtain ⟨_, _, path, back⟩ := done
  obtain ⟨z, w, ret⟩ := back.mp trivial
  exact fun B N l b s mv => no ⟨_, _, _, z, w, path, ret, B, N, l, b, s, mv⟩

private theorem same_state {x y : St S E} {done : Prop}
    (h : Traced M sem E origin l r t J done x y) : x.2.2 = y.2.2 := by
  cases h
  rfl

variable (H : UnifHyp M sem J J sd c c id) (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (hs : Start E D U t p o q) (safe : SafeRet M sem D (Tree.cutOff c l n a) p)
    (fit : Fits sem (Cfg.one U t (Tree.cutOff c l n a) p o) (E.part q))
    (no : ¬ LiveFeedback M sem c E D U t a p o q n)
include H hsd ha hj hs safe fit no

theorem marks (hi : Infs M sem E D (Cfg.one U t (Tree.cutOff c l n a) p o) q) :
    Infs M sem E D (Cfg.one U t (Tree.cutOff c r n a) p o) q := by
  have kill {x y : St S E}
      (done : Traced M sem E (D, Cfg.one U t (Tree.rounds c n a) p o, q) l r t J True x y)
      (inf : (sys M sem E).Inf x) : False := by
    have rest := stops done no
    obtain ⟨_, _, hr, mv, _⟩ := inf.unfold
    have eq := (steps_only hr rest).2
    cases mv with | mk _ he _ _ _ => exact (eq.symm ▸ rest) _ _ _ _ _ he
  rcases begin_trace (r := r) H hsd ha hj hs safe fit with go | done
  · rcases (traced_until H.hW H.hJ).inf go hi with hi | ⟨_, _, _, done, hi⟩
    · exact hi
    · exact (kill done hi).elim
  exact (kill done hi).elim

theorem div_front
    (aut : ∀ K σ b w, sd ⊆ K →
      Supports (↑K : Set A) (Tree.ret b : Tree (thrSigF A F S).R Y) → (b, w) ∈ J K →
      σ.pool.val t = some (l b, w) → Known E K σ q' → Good M sem K σ (E.part q') →
      SafeRet M sem K (r b) w ∧
      ((sys M sem E).Div (K, σ, q') → (sys M sem E).Div (K, σ.setThr t (r b) w, q')))
    (hd : DivAt M sem E D (Cfg.one U t (Tree.cutOff c l n a) p o) q q') :
    DivAt M sem E D (Cfg.one U t (Tree.cutOff c r n a) p o) q q' := by
  have finish {x y : St S E}
      (done : Traced M sem E (D, Cfg.one U t (Tree.rounds c n a) p o, q) l r t J True x y)
      (div : DivAt M sem E x.1 x.2.1 x.2.2 q') : DivAt M sem E y.1 y.2.1 y.2.2 q' := by
    have rest := stops done no
    obtain ⟨sync, hk, path, back⟩ := done
    obtain ⟨K, v, hr, hv⟩ := div
    obtain ⟨st, eq⟩ := steps_only hr rest
    dsimp only at eq
    subst q'
    obtain ⟨b, w, hb⟩ := back.mp trivial
    obtain ⟨inv, ent, left, _⟩ := returns sync hb
    obtain ⟨ok, comp⟩ := aut _ _ b w (hsd.trans (reach_names path)) ent inv left hk sync.good
    exact (switched H.hW sync hk hb ok).divAt _ ⟨_, _, .refl _, comp (Sys.Div.of_sreach st hv)⟩
  rcases begin_trace (r := r) H hsd ha hj hs safe fit with go | done
  swap
  · exact finish done hd
  let sim := traced_until (M := M) (sem := sem) (E := E) (l := l) (r := r) (t := t)
    (origin := (D, Cfg.one U t (Tree.rounds c n a) p o, q)) H.hW H.hJ
  obtain ⟨_, _, path, hv⟩ := hd
  rcases sim.reach go path with ⟨v, hr, next⟩ | ⟨_, _, hr, done, tail⟩
  · rcases sim.div next hv with div | ⟨w, z, hs, done, div⟩
    · obtain ⟨V, σ, b⟩ := v
      have eq : q' = b := same_state next
      subst b
      exact ⟨V, σ, hr, div⟩
    have eq : w.2.2 = q' := (same_state done).trans ((sreach_env hs).trans (same_state next).symm)
    apply prefix_div (hr.trans hs.reach)
    apply finish done
    rw [← eq]
    exact ⟨_, _, .refl _, div⟩
  exact prefix_div hr (finish done ⟨_, _, tail, hv⟩)

end SSA.LoopConversion.Divergence.Proofs

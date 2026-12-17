module

public import Silmaril.SSA.RunEffects.DetLoop.Nonexit.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/-! Replay an unbounded sequence of marked moves using only finite bounds.
The test observer carries the configuration left after releasing the heap.
Its failure to match any single move would be a finite observation. -/

namespace SSA.RunEffects.DetLoop.Proofs

universe u
open Nom SepAlg Pool
open scoped ProdAlg Pointwise

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

-- The label and old table determine the new table, even if an action
-- uses an existential decomposition of the observer's part.
private theorem table_unique {T T₁ T₂ : Tbl A W F} {g g' h h' : Part A W F} {l : Lbl A W F}
    (a : TAct sem T g l T₁ g') (b : TAct sem T h l T₂ h') : T₁ = T₂ := by
  cases a <;> cases b <;> first | rfl | grind

private theorem env_unique {T T₁ T₂ : Tbl A W F} {g g' : Part A W F} {l : Lbl A W F}
    (a : EAct sem T g l T₁ g') (b : EAct sem T g l T₂ g') : T₁ = T₂ := by
  cases a <;> cases b <;> first | rfl | apply table_unique <;> assumption | contradiction | grind

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem move_unique {σ τ ρ : Cfg A S W F X} {g g' : Part A W F} {l : MvLbl A W F X}
    (a : Move sem σ g l τ g') (b : Move sem σ g l ρ g') : τ = ρ := by
  cases a <;> cases b
  · rfl
  · congr 1
    apply env_unique <;> assumption
  · rfl

private def GoodMove (sem : F → Set (Part A W F)) (σ : Cfg A S W F X)
    (g : Part A W F) (l : MvLbl A W F X) (τ : Cfg A S W F X) (g' : Part A W F) : Prop :=
  Move sem σ g l τ g' ∧ Fits sem τ g'

variable {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

private def monitor (S : ActSig.{u}) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X) :
    Pool.Env A W F X where
  Q := E.Q × Option (Cfg A S W F X)
  part v := E.part v.1
  move v B N l acc w := E.move v.1 B N l acc w.1 ∧ ∃ σ, v.2 = some σ ∧
    match w.2 with
    | some τ => GoodMove sem σ (E.part v.1) l τ (E.part w.1)
    | none => ¬ ∃ τ, GoodMove sem σ (E.part v.1) l τ (E.part w.1)

private instance : MulAction (FinPerm A) (monitor S sem E).Q :=
  inferInstanceAs (MulAction (FinPerm A) (E.Q × Option (Cfg A S W F X)))

include hs in
private theorem named (e : E.Named D) : (monitor S sem E).Named D where
  part π fix v := e.part π fix v.1
  known _ _ _ _ _ _ h := e.known _ _ _ _ _ _ h.1
  fresh _ _ _ _ _ _ h := e.fresh _ _ _ _ _ _ h.1
  move π fix v B N l acc w h := by
    obtain ⟨q, opt⟩ := v
    obtain ⟨q', opt'⟩ := w
    obtain ⟨mv, σ, rfl, ok⟩ := h
    refine ⟨e.move π fix _ _ _ _ _ _ mv, π • σ, rfl, ?_⟩
    cases opt' with
    | some τ =>
      change GoodMove sem (π • σ) (E.part (π • q)) (π • l) (π • τ) (E.part (π • q'))
      rw [e.part π fix, e.part π fix]
      exact ⟨ok.1.smul hs π, ok.2.smul hs π⟩
    | none =>
      change ¬ ∃ τ, GoodMove sem (π • σ) (E.part (π • q)) (π • l) τ (E.part (π • q'))
      rw [e.part π fix, e.part π fix]
      rintro ⟨τ, mv', fit⟩
      apply ok
      refine ⟨π⁻¹ • τ, ?_, ?_⟩
      · simpa only [inv_smul_smul] using mv'.smul hs π⁻¹
      · simpa only [inv_smul_smul] using fit.smul hs π⁻¹
  made s v B N l acc w sub support h := by
    obtain ⟨q, opt⟩ := v
    obtain ⟨q', opt'⟩ := w
    obtain ⟨mv, σ, rfl, ok⟩ := h
    have state : Supports (↑s : Set A) q := fun π fix => congrArg Prod.fst (support π fix)
    have cfg : Supports (↑s : Set A) σ :=
      fun π fix => Option.some.inj (congrArg Prod.snd (support π fix))
    obtain ⟨st, label⟩ := e.made _ _ _ _ _ _ _ sub state mv
    refine ⟨fun π fix => Prod.ext (st π fix) ?_, label⟩
    cases opt' with
    | none => rfl
    | some τ =>
      have known : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
      exact congrArg some (ok.1.supports (cfg.mono (Finset.coe_subset.mpr known))
        (MvLbl.supports_iff.mp label) π fix)

private def Tracks (t : A) (k : Tok A F)
    (u : Finset A × Cfg A S W F X × (monitor S sem E).Q) : Prop :=
  (∃ (b : Tree S.R X) (w : W), u.2.1.pool = FMap.single t (b.thrF, (w, k))) ∧
    u.2.2.2 = some (u.2.1.hole t k)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem tracks_next {t : A} {k : Tok A F}
    {u v : Finset A × Cfg A S W F X × (monitor S sem E).Q}
    (tr : (sys M sem (monitor S sem E)).tr u v)
    (track : Tracks t k u) (ok : OkAt M sem (fun _ => ∅) (fun _ => ∅) t v.1 v.2.1) :
    Tracks t k v := by
  obtain ⟨⟨b, w, pool⟩, eq⟩ := track
  have atT : u.2.1.pool.val t = some (b.thrF, (w, k)) := by rw [pool, FMap.val_single_self]
  rcases tr with step | ⟨acc, move⟩
  · cases step with
    | @mk K σ σ' q i B N z fit st fresh =>
      change σ.pool = _ at pool
      change σ.pool.val t = _ at atT
      have mem := st.mem_pool
      rw [pool] at mem
      obtain rfl : i = t := Finset.mem_singleton.mp mem
      rcases b.cases with rfl | ⟨x, rfl⟩ | ⟨⟨a, y⟩, κ, rfl⟩
      · rw [Tree.thrF_bot] at atT
        exact (st.not_bot atT).elim
      · rw [Tree.thrF_ret] at atT
        obtain ⟨-, -, rfl⟩ := st.ret_inv atT
        exact ((ok.out _ _ _ (FMap.val_insert_self _ _ _)).2).elim
      · rw [Tree.thrF_node] at atT
        obtain ⟨_, _, r, _, w', -, -, -, -, -, rfl⟩ := st.base_inv atT
        refine ⟨⟨κ r, w', ?_⟩, ?_⟩
        · simp [Cfg.setThr, pool, fmap_single_insert]
        · simpa only [Cfg.hole_setThr] using eq
  · cases move with
    | @mk K σ σ' q q' B N l z fit obs mv fit' fresh =>
      change σ.pool = _ at pool
      change σ.pool.val t = _ at atT
      have atT' := mv.pool_eq ▸ atT
      obtain ⟨z', hz⟩ := fit'
      obtain ⟨v, hv, -⟩ := hz.hole atT'
      have good : GoodMove sem (σ.hole t k) (E.part q.1) l (σ'.hole t k) (E.part q'.1) :=
        ⟨mv.setThr (FMap.mem_dom_of_eq_some atT) _ _, v, hv⟩
      obtain ⟨-, τ, eq', test⟩ := obs
      have e := Option.some.inj (eq'.symm.trans eq)
      subst τ
      refine ⟨⟨b, w, mv.pool_eq.trans pool⟩, ?_⟩
      change q'.2 = some (σ'.hole t k)
      cases h : q'.2 with
      | none => rw [h] at test; exact (test ⟨_, good⟩).elim
      | some ρ => rw [h] at test; exact congrArg some (move_unique test.1 good.1)

variable {K : Finset A} {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)

private abbrev initial (S : ActSig.{u}) (T : Tbl A W F) (t : A) (p : Part A W F) (o : Option F)
    (q : E.Q) : (monitor S sem E).Q := (q, some (Cfg.one T t ⊥ (emp, p.2) o))

include hs in
private theorem named_start (st : Start E K T t p o q) :
    Start (monitor S sem E) K T t p o (initial S T t p o q) := by
  have sub : supp ((emp : W), p.2) ⊆ K := by
    rw [supp_prod, supp_emp, Finset.empty_union]
    exact (Finset.subset_union_right (s₁ := supp p.1)).trans (by rw [← supp_prod]; exact st.part)
  have h : Start E K T t (emp, p.2) o q := ⟨st.env, st.id, st.tbl, sub, st.tok, st.state⟩
  have known := h.known (c := (⊥ : Tree (thrSigF A F S).R X)) (fun π _ => Tree.smul_bot π)
  exact ⟨named hs st.env, st.id, st.tbl, st.part, st.tok,
    fun π fix => Prod.ext (st.state π fix) (congrArg some (known.pool π fix))⟩

private theorem tracks_reach (valid : ValidRuns M sem (fun _ => ∅) (fun _ => ∅) K b.thrF p)
    (st : Start (monitor S sem E) K T t p o (initial S T t p o q))
    (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q))
    {u : Finset A × Cfg A S W F X × (monitor S sem E).Q}
    (path : (sys M sem (monitor S sem E)).Reach
      (K, Cfg.one T t b.thrF p o, initial S T t p o q) u) : Tracks t p.2 u := by
  induction path with
  | refl =>
    refine ⟨⟨b, p.1, rfl⟩, ?_⟩
    simp [Cfg.hole, Cfg.one, Cfg.setThr, fmap_single_insert]
  | tail r tr ih =>
    exact tracks_next tr ih (valid.runs _ _ _ _ _ _ subset_rfl st (stopOk_empty o) fit _ _ _ (r.tail tr))

-- Reserve extra names only after choosing the finite bound. Renaming cannot
-- turn a failure into a successful match, or an empty pool into a live one.
include hw he hs in
private theorem observed (bounds : NonexitBounds M sem D c p)
    (sub : D ⊆ K) (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    {J : Finset A} {σ : Cfg A S W F X} {v : (monitor S sem E).Q}
    (path : (sys M sem (monitor S sem E)).Reach
      (K, Cfg.one T t c p o, initial S T t p o q) (J, σ, v)) :
    v.2 ≠ none ∧ σ.pool.dom ≠ ∅ := by
  have start := named_start (S := S) hs st
  obtain ⟨a, s, b, _, τ, ha, reach, ends, le, valid⟩ :=
    bounds _ _ _ _ _ _ sub start fit _ _ _ path
  have known := start.known (ha.mono (Finset.coe_subset.mpr sub))
  have rel : MoreRel (monitor S sem E) K s
      (K, Cfg.one T t a p o, initial S T t p o q)
      (K ∪ s, Cfg.one T t a p o, initial S T t p o q) := by
    refine ⟨subset_rfl, known, 1, fun _ _ => rfl, ?_⟩
    rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl), one_smul, one_smul]
  obtain ⟨_, more, -, -, π, -, rfl⟩ := (more_sim hw he hs start.env s).reach rel reach
  have inc : D ∪ s ⊆ K ∪ s := Finset.union_subset_union sub subset_rfl
  have big := start.mono (Finset.subset_union_left (s₂ := s))
  have v' := valid.mono inc
  constructor
  · intro bad
    obtain ⟨_, _, upper⟩ :=
      le.shows.covers _ _ _ _ _ _ inc big (stopOk_empty o) (fits_one_iff.mp fit) _ ⟨_, _, more⟩
    have eq := (tracks_reach v' big (fits_one_iff.mp fit) upper).2
    change π • v.2 = some _ at eq
    rw [bad] at eq
    cases eq
  · intro empty
    have empty' : (π • τ).pool.dom = ∅ := by simp [ends empty]
    obtain ⟨-, _, upper⟩ :=
      le.shows.ends _ _ _ _ _ _ inc big (stopOk_empty o) (fits_one_iff.mp fit) _ _ ⟨empty', _, more⟩
    obtain ⟨⟨_, _, eq⟩, -⟩ := tracks_reach v' big (fits_one_iff.mp fit) upper
    rw [eq] at empty'
    exact Finset.singleton_ne_empty _ empty'

private abbrev State (S : ActSig.{u}) (E : Pool.Env A W F X) := Finset A × Cfg A S W F X × E.Q

-- Silent steps can be skipped. For observer moves, the smaller
-- reservation on the released side preserves every freshness test.
private structure Shadow (M : Machine A S W) (sem : F → Set (Part A W F))
    (start : State S (monitor S sem E)) (u v : State S E) : Prop where
  path : (sys M sem (monitor S sem E)).Reach start (u.1, u.2.1, u.2.2, some v.2.1)
  same : v.2.2 = u.2.2
  sub : v.1 ⊆ u.1
  known : Known E v.1 v.2.1 v.2.2
  fit : Fits sem v.2.1 (E.part v.2.2)
  bot : v.2.1.AtBot

section Simulation

variable {src : State S (monitor S sem E)} {u v u' : State S E}
  (safe : ∀ w : State S (monitor S sem E), (sys M sem (monitor S sem E)).Reach src w → w.2.2.2 ≠ none)

private theorem Shadow.step (h : Shadow (E := E) M sem src u v) (st : (sys M sem E).step u u') :
    Shadow (E := E) M sem src u' v := by
  cases st with
  | mk fit st fresh =>
    exact ⟨h.path.tail (.inl (.mk fit st fresh)), h.same,
      (h.sub.trans Finset.subset_union_left).trans Finset.subset_union_left, h.known, h.fit, h.bot⟩

include safe in
private theorem Shadow.move {acc : Bool} (h : Shadow (E := E) M sem src u v) (mv : (sys M sem E).move u acc u') :
    ∃ v', (sys M sem E).move v acc v' ∧ Shadow (E := E) M sem src u' v' := by
  obtain ⟨J, τ, r⟩ := v
  cases mv with
  | @mk K σ σ' q q' B N l z fit obs mv fit' fresh =>
    have eq : r = q := h.same
    subst r
    have next (opt : Option (Cfg A S W F X))
        (test : (monitor S sem E).move (q, some τ) B N l acc (q', opt)) :
        (sys M sem (monitor S sem E)).Reach src (K ∪ N ∪ supp z.1, σ', q', opt) :=
      h.path.tail (.inr ⟨acc, .mk fit test mv fit' fresh⟩)
    obtain ⟨τ', good⟩ : ∃ τ', GoodMove sem τ (E.part q) l τ' (E.part q') := by
      by_contra fail
      exact safe _ (next none ⟨obs, τ, rfl, fail⟩) rfl
    obtain ⟨x, hx⟩ := h.fit
    have small : supp x.1 ⊆ J := h.known.supp_whole hx
    have sep := fresh.mono_right ((Finset.union_subset subset_rfl small).trans
      (h.sub.trans Finset.subset_union_left))
    have known := h.known.made obs good.1
    have sub : J ∪ N ∪ supp x.1 ⊆ K ∪ N ∪ supp z.1 :=
      Finset.union_subset ((Finset.union_subset_union h.sub subset_rfl).trans Finset.subset_union_left)
        (((small.trans h.sub).trans Finset.subset_union_left).trans Finset.subset_union_left)
    refine ⟨_, .mk hx obs good.1 good.2 sep, next (some τ') ⟨obs, τ, rfl, good⟩, rfl, sub, ?_, good.2, ?_⟩
    · exact known.mono ((Finset.union_subset_union subset_rfl (h.known.env.known _ _ _ _ _ _ obs)).trans
        Finset.subset_union_left)
    · obtain ⟨i, p, atBot⟩ := h.bot
      exact ⟨i, p, by rw [good.1.pool_eq]; exact atBot⟩

include safe in
private theorem Shadow.reach (h : Shadow (E := E) M sem src u v) (path : (sys M sem E).Reach u u') :
    ∃ v', (sys M sem E).Reach v v' ∧ Shadow (E := E) M sem src u' v' := by
  induction path with
  | refl => exact ⟨v, .refl _, h⟩
  | tail _ tr ih =>
    obtain ⟨_, r, h'⟩ := ih
    rcases tr with st | ⟨_, mv⟩
    · exact ⟨_, r, h'.step st⟩
    · obtain ⟨_, mv', h''⟩ := h'.move safe mv
      exact ⟨_, r.trans (.move mv'), h''⟩

include safe in
private theorem Shadow.inf (h : Shadow (E := E) M sem src u v) (inf : (sys M sem E).Inf u) :
    (sys M sem E).Inf v :=
  Sys.inf_of (fun _ _ _ => Shadow.reach safe)
    (fun _ _ _ h mv => let ⟨_, mv', h'⟩ := h.move safe mv; ⟨_, _, .refl _, mv', h'⟩) h inf

end Simulation

include hw he hs in
private theorem follow (bounds : NonexitBounds M sem D c p) (release : Releases M sem D b p)
    (sub : D ⊆ K) (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    PoolLe M sem E K (Cfg.one T t c p o) (Cfg.one T t b.thrF p o) q := by
  let src := (K, Cfg.one T t c p o, initial (sem := sem) (E := E) S T t p o q)
  let τ : Cfg A S W F X := Cfg.one T t ⊥ (emp, p.2) o
  have start := named_start (S := S) hs st
  have known : Known E K τ q := ⟨st.env, fun π fix =>
    Option.some.inj (congrArg Prod.snd (start.state π fix)), st.state⟩
  have emptyFit : Fits sem τ (E.part q) := by
    obtain ⟨_, hf⟩ := fit
    obtain ⟨v, hv, -⟩ := hf.hole (t := t) (h := p.1) (k := p.2) (FMap.val_single_self _ _)
    exact ⟨v, by simpa [τ, Cfg.hole, Cfg.one, Cfg.setThr, fmap_single_insert] using hv⟩
  have shadow : Shadow (E := E) M sem src (K, Cfg.one T t c p o, q) (K, τ, q) :=
    ⟨.refl _, rfl, subset_rfl, known, emptyFit, t, _, FMap.val_single_self _ _⟩
  have safe : ∀ w, (sys M sem (monitor S sem E)).Reach src w → w.2.2.2 ≠ none :=
    fun _ h => (observed hs hw he bounds sub st fit h).1
  have clear := release _ _ _ _ _ _ sub st (fits_one_iff.mp fit)
  have cover : ∀ q', Covers M sem E K (Cfg.one T t c p o) q q' →
      DivAt M sem E K (Cfg.one T t b.thrF p o) q q' := by
    rintro q' ⟨_, _, reach⟩
    obtain ⟨⟨J, ρ, r⟩, path, paired⟩ := shadow.reach safe reach
    have eq : r = q' := paired.same
    subst r
    exact ⟨J, ρ, clear.trans path, .of_bot paired.bot⟩
  refine ⟨?_, ?_, ?_, fun h => Sys.Inf.of_reach clear (shadow.inf safe h)⟩
  · rintro _ _ ⟨empty, _, reach⟩
    obtain ⟨_, _, paired⟩ := shadow.reach safe reach
    exact ((observed hs hw he bounds sub st fit paired.path).2 empty).elim
  · intro q' h
    obtain ⟨J, ρ, path, -⟩ := cover q' h
    exact ⟨J, ρ, path⟩
  · rintro q' ⟨J, ρ, reach, -⟩
    exact cover q' ⟨J, ρ, reach⟩

include hw he hs in
public theorem nonexit_le (bounds : NonexitBounds M sem D c p) (release : Releases M sem D b p)
    (valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (upper : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D b.thrF p)
    (nb : NbR M sem (fun _ => ∅) D c p) : LeRet M sem D c b.thrF p where
  valid := valid
  valid' := upper
  shows.ends _ _ _ _ _ _ _ sub st _ fit := (follow hs hw he bounds release sub st fit).ends
  shows.covers _ _ _ _ _ _ _ sub st _ fit := (follow hs hw he bounds release sub st fit).covers
  shows.divAt _ _ _ _ _ _ _ sub st _ fit := (follow hs hw he bounds release sub st fit).divAt
  shows.infs _ _ _ _ _ _ _ sub st _ fit := (follow hs hw he bounds release sub st fit).infs
  stuck E _ K q t T o sub st stop fit q' h := (nbR_iff.mp nb E K q t T o sub st stop fit q' h).elim

end SSA.RunEffects.DetLoop.Proofs

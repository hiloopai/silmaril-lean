module

public import Silmaril.SSA.RunEffects.DetLoop.Nonexit.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/-! Replay an unbounded sequence of marked moves using only finite bounds.
The test observer carries the configuration left after releasing the heap.
Its failure to match any single move would be a finite observation. -/

public section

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

end SSA.RunEffects.DetLoop.Proofs

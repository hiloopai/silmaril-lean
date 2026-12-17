module

public import Silmaril.SSA.LocalDivergence.Stationary.Thms

/-!
# Lifting autonomous divergence to divergence after interaction

Adapted from Silmaril's `LocalDivergence` (Switch, Prepare and Boundary)
and Neel Krishnaswami’s `lean/SSA/Thread/PoolSync.lean`. An arbitrary
continuation can replace the projected loop. At a feedback boundary
we compare it with finitely many source rounds. The finite path
argument is shared by the proofs of divergence and well-founded
mark tests. See `NOTICES/KrishnaswamiSSA`.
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
variable {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q q' : E.Q} {p : Part A W F}
  {Y : Type u} [Nominal A Y]
  {J : Finset A → Set (Y × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {a : Y}

variable {l r : Y → Tree (thrSigF A F S).R X} {ρ : Cfg A S W F (X ⊕ Y)}

theorem returns (h : Sync M sem l r t J D ρ σ σ' g)
    (ht : ρ.pool.val t = some (Tree.ret (Sum.inr a), p)) :
    (a, p) ∈ J D ∧ Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) ∧
    σ.pool.val t = some (l a, p) ∧ σ'.pool.val t = some (r a, p) := by
  refine ⟨(h.no_inr ht).2, Machine.supports_ret_inr.mp (h.shadow.safe _ _ _ ht).supports, ?_, ?_⟩
  · obtain ⟨_, hu, hb⟩ := h.left.thr ht
    rwa [show _ = Tree.bind _ _ from hb, Tree.ret_bind] at hu
  obtain ⟨_, hu, hb⟩ := h.right.thr ht
  rwa [show _ = Tree.bind _ _ from hb, Tree.ret_bind] at hu

omit [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A X] [Nominal A Y]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem lift_binds (v : Tree (thrSigF A F S).R X) (k : Y → Tree (thrSigF A F S).R X) :
    Bnd k (Tree.bind v fun x => Tree.ret (Sum.inl x)) v := by
  unfold Bnd
  rw [Tree.bind_assoc]
  simp only [Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]

theorem switched (hw : NomSepAlg.W1 A W) (h : Sync M sem l r t J D ρ σ σ' (E.part q))
    (hk : Known E D σ q) (ht : ρ.pool.val t = some (Tree.ret (Sum.inr a), p))
    (hs : SafeRet M sem D (r a) p) :
    PoolLe M sem E D (σ.setThr t (r a) p) σ' q := by
  obtain ⟨_, _, h₁, h₂⟩ := returns h ht
  have hG := h.good.setThr h₁ hs subset_rfl (stopOk_empty _)
  have hl := h.left.setThr t (lift_binds (r a) l) p
  have hr := h.right.setThr t (lift_binds (r a) r) p
  rw [Cfg.setThr_self h₂] at hr
  refine Sync.poolLe_none hw (t := t) ⟨⟨hl.fits_iff.mp hG.fits, fun s w u hu => ?_⟩, hl, hr, hG⟩
    (hk.setThr h₁ hs.supports) (Cfg.supports_thr hk.pool h₁).1
  by_cases he : s = t
  · subst s
    change (ρ.pool.insert t _).val t = _ at hu
    rw [FMap.val_insert_self] at hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
    exact (safeD_inl hs t t).conseq (fun _ => subset_rfl) (fun _ => Set.empty_subset _)
  change (ρ.pool.insert t _).val s = _ at hu
  rw [FMap.val_insert_of_ne _ he] at hu
  exact (h.shadow.safe s w u hu).conseq
    (fun _ _ hh z hz => (he (hh z hz).1).elim) (fun _ => subset_rfl)

variable (H : UnifHyp M sem J J sd c c id) {d : Y → Tree (thrSigF A F S).R X}
    (cmp : ∀ n D a p, sd ⊆ D →
      Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
      Le M sem D (Tree.cutOff c d n a) (d a) p)

abbrev St (S : ActSig.{u}) (E : Env A W F X) := Finset A × Cfg A S W F X × E.Q

variable {P : St S E → Prop}
  (earlier : ∀ {u v}, (sys M sem E).Reach u v → P v → P u)
  (undo : ∀ n D a p, sd ⊆ D →
    Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
    ∀ σ q, σ.pool.val t = some (d a, p) → Known E D σ q → Good M sem D σ (E.part q) →
      P (D, σ.setThr t (Tree.cutOff c d n a) p, q) → P (D, σ, q))

include H cmp undo in
private theorem prepare (hsd : sd ⊆ D)
    (h : Sync M sem (Tree.dagger c) d t J D ρ σ σ' (E.part q))
    (hk : Known E D σ' q) (hg : Good M sem D σ' (E.part q))
    {s : A} {v : Cfg A S W F X} (ht : Step M sem σ (E.part q) s B N v) :
    ∃ ρ₁ σ₁, (∀ a p, ρ₁.pool.val s ≠ some (Tree.ret (Sum.inr a), p)) ∧
      Sync M sem (Tree.dagger c) d t J D ρ₁ σ σ₁ (E.part q) ∧
      Known E D σ₁ q ∧ Good M sem D σ₁ (E.part q) ∧
      (P (D, σ₁, q) → P (D, σ', q)) := by
  by_cases hb : ∃ a p, ρ.pool.val s = some (Tree.ret (Sum.inr a), p)
  swap
  · exact ⟨ρ, σ', fun a p he => hb ⟨a, p, he⟩, h, hk, hg, id⟩
  obtain ⟨a, p, hb⟩ := hb
  have eq := (h.no_inr hb).1
  subst s
  obtain ⟨hi, ha, hl, hr⟩ := returns h hb
  obtain ⟨n, hn⟩ := Tree.rounds_ne_ret_inr (ht.ne_bot hl)
  let w := Tree.rounds c n a
  let u := Tree.cutOff c d n a
  have le := cmp n D a p hsd ha hi
  have hk' := hk.setThr hr le.safe.supports
  have hg' := hg.setThr hr le.safe subset_rfl (stopOk_empty _)
  have hL := h.left.setThr t (show Bnd (Tree.dagger c) w (Tree.dagger c a)
    from Tree.dagger_rounds c n a) p
  rw [Cfg.setThr_self hl] at hL
  have hR := h.right.setThr t (show Bnd d w u from rfl) p
  have hsafe : M.SafeD sem (syncPost t J t) (ρ.stopPost sem t) D w p :=
    (safeD_rounds H.hcs H.hc n hsd ha hi).conseq
      (by rintro _ ⟨x, r⟩ hx z rfl; exact ⟨rfl, hx⟩) (fun _ => Set.empty_subset _)
  have hsh := h.shadow.of_setThr (syncPost_mono H.hJ) rfl subset_rfl subset_rfl
    (hL.fits_iff.mp h.good.fits) (fun _ _ he => he) hsafe
  refine ⟨_, _, ?_, ⟨hsh, hL, hR, h.good⟩, hk', hg', ?_⟩
  · intro z r hz
    change (ρ.pool.insert t _).val t = _ at hz
    rw [FMap.val_insert_self] at hz
    exact hn n le_rfl z (Prod.mk.inj (Option.some.inj hz)).1
  exact undo n D a p hsd ha hi σ' q hr hk hg

omit [MulAction (FinPerm A) E.Q] [Nominal A X] [∀ k, Nominal A (S.Arg k)] in
theorem prefix_div {u v : St S E} (hr : (sys M sem E).Reach u v)
    (hd : DivAt M sem E v.1 v.2.1 v.2.2 q') : DivAt M sem E u.1 u.2.1 u.2.2 q' := by
  obtain ⟨K, w, hv, hd⟩ := hd
  exact ⟨K, w, hr.trans hv, hd⟩

variable (aut : ∀ D σ a p, sd ⊆ D →
    Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
    σ.pool.val t = some (Tree.dagger c a, p) → Known E D σ q' → Good M sem D σ (E.part q') →
    (sys M sem E).Div (D, σ, q') → (sys M sem E).Div (D, σ.setThr t (d a) p, q'))

include H cmp aut in
private theorem last (hsd : sd ⊆ D)
    (h : Sync M sem (Tree.dagger c) d t J D ρ σ σ' (E.part q'))
    (hk : Known E D σ q') (hd : (sys M sem E).Div (D, σ, q')) : DivAt M sem E D σ' q' q' := by
  apply Classical.byContradiction
  intro hn
  apply hn
  refine ⟨_, _, .refl _, fun v => ∃ D ρ σ σ', v = (D, σ', q') ∧ sd ⊆ D ∧
    Sync M sem (Tree.dagger c) d t J D ρ σ σ' (E.part q') ∧ Known E D σ q' ∧
    (sys M sem E).Div (D, σ, q') ∧ ¬ DivAt M sem E D σ' q' q',
    ⟨_, _, _, _, rfl, hsd, h, hk, hd, hn⟩, ?_⟩
  rintro _ ⟨D, ρ, σ, σ', rfl, hsd, hs, hk, hd, hn⟩
  have avoid : ∀ a p, ρ.pool.val t ≠ some (Tree.ret (Sum.inr a), p) := by
    intro a p he
    obtain ⟨hi, ha, hl, _⟩ := returns hs he
    have endDiv := aut D σ a p hsd ha hi hl hk hs.good hd
    exact hn ((switched H.hW hs hk he (cmp 0 D a p hsd ha hi).safe').divAt q' ⟨_, _, .refl _, endDiv⟩)
  rcases hd.unfold with hb | ⟨_, he, hv⟩
  · exact .inl (hs.atBot avoid hb)
  have hk' := Known.step H.hW hk he
  cases he with
  | mk hf ht hd =>
    obtain ⟨_, _, ht', hs'⟩ := hs.step H.hJ avoid ht (Disjoint.mono_right Finset.subset_union_left hd)
    have he' := EStep.mk (part := E.part) (hs.right.fitsAt_iff.mpr (hs.left.fitsAt_iff.mp hf)) ht' hd
    refine .inr ⟨_, he', _, _, _, _, rfl,
      (hsd.trans Finset.subset_union_left).trans Finset.subset_union_left,
      hs'.mono H.hJ Finset.subset_union_left, hk', hv, ?_⟩
    exact fun h => hn (prefix_div (.step he') h)

include H cmp undo earlier in
/-- Follow a finite source path through synchronized pool states.
The demand on the target must allow prefixing and replacing a
finite unfolding by the fallback at an admitted backedge. -/
theorem walk {u : St S E} {K : Finset A} {v : Cfg A S W F X}
    (path : (sys M sem E).Reach u (K, v, q'))
    (finish : ∀ ρ σ', sd ⊆ K → Sync M sem (Tree.dagger c) d t J K ρ v σ' (E.part q') →
      Known E K v q' → Known E K σ' q' → Good M sem K σ' (E.part q') → P (K, σ', q'))
    (hsd : sd ⊆ u.1)
    (h : Sync M sem (Tree.dagger c) d t J u.1 ρ u.2.1 σ' (E.part u.2.2))
    (hk : Known E u.1 u.2.1 u.2.2)
    (hk' : Known E u.1 σ' u.2.2) (hg : Good M sem u.1 σ' (E.part u.2.2)) :
    P (u.1, σ', u.2.2) := by
  induction path using Relation.ReflTransGen.head_induction_on generalizing ρ σ' with
  | refl => exact finish _ _ hsd h hk hk' hg
  | @head u w he _ ih =>
    rcases he with ht | ⟨b, ht⟩
    · have hnext := Known.step H.hW hk ht
      cases ht with
      | mk hf hs hd =>
        obtain ⟨ρ₁, σ₁, hn, h₁, hk₁, hg₁, back⟩ := prepare H cmp undo hsd h hk' hg hs
        obtain ⟨_, _, ht', hs'⟩ :=
          LocalDivergence.sync_actor H.hJ h₁ hn hs (Disjoint.mono_right Finset.subset_union_left hd)
        have he' := EStep.mk (part := E.part) (h₁.right.fitsAt_iff.mpr (h₁.left.fitsAt_iff.mp hf)) ht' hd
        apply back
        apply earlier (.step he')
        exact ih ((hsd.trans Finset.subset_union_left).trans Finset.subset_union_left)
          (hs'.mono H.hJ Finset.subset_union_left) hnext (Known.step H.hW hk₁ he') (EStep.good he' hg₁)
    have hnext := Known.move hk ht
    cases ht with
    | mk hf he hm hf' hd =>
      obtain ⟨_, _, hm', hs', _⟩ := h.move H.hJ hm hf'
      have he' := EMove.mk (part := E.part) (mv := fun q B N l q' => E.move q B N l b q')
        (h.right.fitsAt_iff.mpr (h.left.fitsAt_iff.mp hf)) he hm'
        (hs'.right.fits_iff.mpr (hs'.left.fits_iff.mp hf')) hd
      apply earlier (.move (b := b) he')
      exact ih ((hsd.trans Finset.subset_union_left).trans Finset.subset_union_left)
        (hs'.mono H.hJ (Finset.subset_union_left.trans Finset.subset_union_left))
        hnext (Known.move (M := M) hk' he') (EMove.good he' hg)

include H cmp in
theorem begin_walk {T : Tbl A W F} {o : Option F} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    let old := Cfg.one T t (Tree.dagger c a) p o
    let new := Cfg.one T t (d a) p o
    ∃ ρ, Sync M sem (Tree.dagger c) d t J D ρ old new (E.part q) ∧
      Known E D old q ∧ Known E D new q ∧ Good M sem D new (E.part q) := by
  have hl : SafeRet M sem D (Tree.dagger c a) p := Machine.SafeD.dagger H.hcs H.hc hsd ha hj
  have hr : SafeRet M sem D (d a) p := (cmp 0 D a p hsd ha hj).safe'
  let u := Tree.rounds c 0 a
  have hu : Tree.bind u (Sum.elim Tree.ret (Tree.dagger c)) = Tree.dagger c a :=
    (Tree.dagger_rounds c 0 a).symm
  have h := Sync.one (d := Tree.dagger c) (d' := d)
    (safeD_rounds H.hcs H.hc 0 hsd ha hj) (hu.symm ▸ hl) (stopOk_empty o) (hu.symm ▸ hf)
  simp only [Tree.rounds, Tree.ret_bind, Sum.elim_inr] at h
  have h' : Sync M sem (Tree.dagger c) d t J D
      (Cfg.one T t u p o) (Cfg.one T t (Tree.dagger c a) p o)
      (Cfg.one T t (d a) p o) (E.part q) := by
    refine ⟨⟨h.shadow.fits, fun s w r hw => ?_⟩, h.left, h.right, h.good⟩
    exact (h.shadow.safe s w r hw).conseq
      (fun _ _ hx z he => ⟨(hx z he).1, (hx z he).2.2.2⟩) (fun _ => subset_rfl)
  exact ⟨_, h', hs.known hl.supports, hs.known hr.supports, hr.good_one (fits_one_iff.mp hf)⟩

include H cmp aut in
theorem observed {T : Tbl A W F} {o : Option F} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (d a) p o) q q' := by
  obtain ⟨_, sync, hk, hk', good⟩ := begin_walk H cmp hsd ha hj hs hf
  obtain ⟨_, _, path, hd⟩ := hd
  let P := fun u : St S E => DivAt M sem E u.1 u.2.1 u.2.2 q'
  refine walk H cmp (P := P) (fun r => prefix_div r) ?_ path
    (fun _ _ base h kn _ _ => last H cmp aut base h kn hd) hsd sync hk hk' good
  intro n K b w base ent inv σ z ht kn gd yes
  have le := cmp n K b w base ent inv
  have hnew : (σ.setThr t (Tree.cutOff c d n b) w).pool.val t = some (Tree.cutOff c d n b, w) :=
    FMap.val_insert_self _ _ _
  have res := (Le.replace H.hW H.hM H.hE H.hI H.hsem le subset_rfl hnew
    (kn.setThr ht le.safe.supports) (gd.setThr ht le.safe subset_rfl (stopOk_empty _))).2.2.1 q' yes
  rwa [Cfg.setThr_setThr, Cfg.setThr_self ht] at res

end SSA.LoopConversion.Divergence.Proofs

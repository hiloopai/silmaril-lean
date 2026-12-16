module

public import Silmaril.Proofs.SSA.PoolTraces.Exchange

/-! Adapt synchronization up to the return of a shared prefix. The
returned thread may then resume an open continuation.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolSync`, `PoolCong`. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {Y Z : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 Z] {R : Discipline M sem Y}

structure OpenSync (R : Discipline M sem Y)
    (d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y) (t : 𝔸) (Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml))
    (D : Finset 𝔸) (σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)) (σ σ' : Cfg 𝔸 S W Fml Y) (g : Part 𝔸 W Fml) :
    Prop where
  /-- the pool before the continuations is good -/
  shadow : GoodQ M sem (syncPost t Qt) D σ₀ g
  /-- the first pool goes on with `d` -/
  left : PRel (Bnd d) InlRel σ₀ σ
  /-- the second pool goes on with `d'` -/
  right : PRel (Bnd d') InlRel σ₀ σ'
  /-- The unfinished pool satisfies the local typing discipline. -/
  good : Checked R D σ g
  other : Checked R D σ' g

namespace OpenSync

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' σ₁ : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}

/-- A thread that has returned on the right is `t`, with a part of `Qt`. -/
theorem no_inr (hS : OpenSync R d d' t Qt D σ₀ σ σ' g) {s : 𝔸} {z : Z} {p : Part 𝔸 W Fml}
    (hs : σ₀.pool.val s = some (Tree.ret (Sum.inr z), p)) : s = t ∧ (z, p) ∈ Qt D :=
  (hS.shadow.safe s _ p hs).unfold.ret (Sum.inr z) rfl z rfl

theorem mono (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : OpenSync R d d' t Qt D σ₀ σ σ' g)
    (hD : D ⊆ D') : OpenSync R d d' t Qt D' σ₀ σ σ' g :=
  ⟨hS.shadow.mono (syncPost_mono hQt) hD, hS.left, hS.right, hS.good.mono hD, hS.other.mono hD⟩

/-- A thread other than `t`, or `t` if it has not returned, is not at a result on the right. -/
theorem ne_inr (hS : OpenSync R d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸}
    {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {p : Part 𝔸 W Fml} (hs : σ₀.pool.val s = some (a, p))
    (z : Z) : a ≠ Tree.ret (Sum.inr z) := by
  rintro rfl
  obtain ⟨rfl, -⟩ := hS.no_inr hs
  exact hnt z p hs

/-- **A step.**  If `t` has not returned, a step of `σ` is a step of `σ'`, and of `σ₀`. -/
theorem step (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : OpenSync R d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ₁) (hd : Disjoint B D) :
    ∃ σ₀₁ σ₁', Step M sem σ' g s B N σ₁' ∧ OpenSync R d d' t Qt (D ∪ N) σ₀₁ σ₁ σ₁' g := by
  obtain ⟨σ₀₁, hs₀, hR₀⟩ := h.rel hS.left.flip (fun c a p hc ha hcb => by
    obtain ⟨c', hc', hb⟩ := hS.left.thr ha
    obtain rfl : c = c' := (Prod.mk.inj (Option.some.inj (hc.symm.trans hc'))).1
    rw [show c = Tree.bind a (Sum.elim Tree.ret d) from hb] at hcb ⊢
    exact (head_bnd d (fun e => hcb (by rw [e, Tree.bot_bind])) (hS.ne_inr hnt ha)).flip)
  obtain ⟨σ₁', hs', hR'⟩ := hs₀.rel hS.right (fun a c' p ha hc' hab => by
    obtain ⟨c'', hc'', hb⟩ := hS.right.thr ha
    obtain rfl : c' = c'' := (Prod.mk.inj (Option.some.inj (hc'.symm.trans hc''))).1
    rw [show c' = Tree.bind a (Sum.elim Tree.ret d') from hb]
    exact head_bnd d' hab (hS.ne_inr hnt ha))
  exact ⟨σ₀₁, σ₁', hs', hS.shadow.step (syncPost_mono hQt) hs₀ hd, hR₀.flip, hR',
    hS.good.step h hd, hS.other.step hs' hd⟩

/-- **A move.**  A move of the environment beside `σ` is the move beside `σ'`, and a move beside
`σ₀`. -/
theorem move (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : OpenSync R d d' t Qt D σ₀ σ σ' g)
    {l : MvLbl 𝔸 W Fml Y} (h : Move sem σ g l σ₁ g') (hfit : Fits sem σ₁ g') :
    ∃ σ₀₁ σ₁', Move sem σ' g l σ₁' g' ∧ OpenSync R d d' t Qt D σ₀₁ σ₁ σ₁' g' ∧
      σ₀₁.pool = σ₀.pool := by
  obtain ⟨l₀, σ₀₁, hm₀, hR₀, hl₀⟩ := h.rel hS.left.flip
  obtain ⟨l', σ₁', hm', hR', hl'⟩ := hm₀.rel hS.right
  obtain rfl := lrel_inl hl₀ hl'
  exact ⟨σ₀₁, σ₁', hm', ⟨hS.shadow.move (syncPost_mono hQt) hm₀ (hR₀.fits_iff.2 hfit), hR₀.flip,
    hR', hS.good.move h hfit, hS.other.move hm' (hR'.fits_iff.2 (hR₀.fits_iff.2 hfit))⟩, hm₀.ids.1⟩

/-- If `t` has not returned, a thread of `σ` at `⊥` is at `⊥` in `σ'`. -/
theorem atBot (hS : OpenSync R d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) (hb : σ.AtBot) : σ'.AtBot := by
  obtain ⟨s, p, hs⟩ := hb
  obtain ⟨a, ha, hbot⟩ := hS.left.thr' hs
  obtain ⟨c', hc', hb'⟩ := hS.right.thr ha
  refine ⟨s, p, ?_⟩
  rw [hc']
  have hbot' : (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = Tree.bind a (Sum.elim Tree.ret d) := hbot
  rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · rw [show c' = Tree.bind ⊥ (Sum.elim Tree.ret d') from hb', Tree.bot_bind]
  · cases x with
    | inl y =>
      rw [Tree.ret_bind] at hbot'
      exact (Tree.bot_ne_ret _ hbot').elim
    | inr z => exact (hS.ne_inr hnt ha z rfl).elim
  · rw [Tree.bind_node] at hbot'
    exact (Tree.bot_ne_node _ _ hbot').elim

/-- The outboxes of the two pools agree. -/
theorem out_eq (hS : OpenSync R d d' t Qt D σ₀ σ σ' g) : σ'.out = σ.out := by
  have ho : σ'.out = σ.out := FMap.ext_val (funext fun a => by
    rcases hS.left.out a with ⟨e, e'⟩ | ⟨x, y, ex, ey, hx, hp⟩
    · rw [e', hS.right.out.none_left e]
    · obtain ⟨y', ey', hx', hp'⟩ := hS.right.out.left ex
      have e1 : y'.1 = y.1 := Sum.inl.inj ((show x.1 = Sum.inl y'.1 from hx').symm.trans hx)
      rw [ey, ey']
      exact congrArg some (Prod.ext e1 (hp'.trans hp.symm)))
  exact ho

theorem eq_of_empty (hS : OpenSync R d d' t Qt D σ₀ σ σ' g) (he : σ.pool.dom = ∅) : σ' = σ := by
  have hp : σ'.pool = σ.pool := FMap.ext_val (funext fun a => by
    have h0 : σ₀.pool.val a = none := hS.left.pool.none_right
      (FMap.not_mem_dom_iff.1 (by rw [he]; exact Finset.notMem_empty a))
    rw [hS.left.pool.none_left h0, hS.right.pool.none_left h0])
  have ho := hS.out_eq
  obtain ⟨T, pool, tok, out, rest⟩ := σ
  obtain ⟨T', pool', tok', out', rest'⟩ := σ'
  obtain rfl : T' = T := hS.right.tbl.trans hS.left.tbl.symm
  obtain rfl : tok' = tok := hS.right.tok.trans hS.left.tok.symm
  obtain rfl : rest' = rest := hS.right.rest.trans hS.left.rest.symm
  obtain rfl : pool' = pool := hp
  obtain rfl : out' = out := ho
  rfl

end OpenSync

/-! ## The two pools beside an environment -/

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

/-- Two states of the two pools beside `E`: they know the same names, with the same state of `E`, and
the names of the first are known.  The id `t` is known, and while `t` is a thread it may stop with
a part of `Sp`, by its run token.  The flag says whether the thread `t` has returned on the right. -/
inductive OpenSyncSt (R : Discipline M sem Y) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y) (t : 𝔸)
    (Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (b : Prop) :
    Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop
  | mk {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q} :
      OpenSync R d d' t Qt D σ₀ σ σ' (E.part q) → Known E D σ q → t ∈ D →
      (t ∈ σ.pool.dom → StopOk sem Sp (σ.tok.val t)) →
      (b ↔ ∃ z p, σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) →
      OpenSyncSt R E d d' t Qt Sp b (D, σ, q) (D, σ', q)

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- The two pools take the same steps, beside the same moves, until `t` returns on the right. -/
theorem until_open (hW : NomSepAlg.W1 𝔸 W) (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) :
    (sys M sem E).Until (sys M sem E) (OpenSyncSt R E d d' t Qt Sp False)
      (OpenSyncSt R E d d' t Qt Sp True) where
  step := by
    rintro u v u' hR hstep
    obtain @⟨D, σ₀, σ, σ', q, hS, hK, htD, hSp, hb⟩ := hR
    have hK' := hK.step hW hstep
    cases hstep with
    | @mk _ _ σ₁ _ s B N z hF hs hd =>
      have htB : t ∉ B := fun h =>
        Finset.disjoint_left.1 hd h (Finset.mem_union_left _ htD)
      have htD' : t ∈ D ∪ N ∪ supp z.1 :=
        Finset.mem_union_left _ (Finset.mem_union_left _ htD)
      have hSp' : t ∈ σ₁.pool.dom → StopOk sem Sp (σ₁.tok.val t) := fun ht => by
        rw [hs.tok_of htB ht]
        exact hSp ((Finset.mem_union.1 (hs.pool_dom ht)).resolve_right htB)
      have hnt : ∀ z p, _ ≠ some (Tree.ret (Sum.inr z), p) := fun z p e => hb.2 ⟨z, p, e⟩
      obtain ⟨σ₀₁, σ₁', hs', hS'⟩ := hS.step hQt hnt hs (hd.mono_right Finset.subset_union_left)
      have hS'' := hS'.mono hQt (Finset.subset_union_left (s₂ := supp z.1))
      refine ⟨(D ∪ N ∪ supp z.1, σ₁', q),
        EStep.mk (hS.right.fitsAt (hS.left.fitsAt_iff.1 hF)) hs' hd, ?_⟩
      by_cases hsw : ∃ z p, σ₀₁.pool.val t = some (Tree.ret (Sum.inr z), p)
      · exact Or.inr (OpenSyncSt.mk hS'' hK' htD' hSp' (iff_of_true trivial hsw))
      · exact Or.inl (OpenSyncSt.mk hS'' hK' htD' hSp' (iff_of_false id hsw))
  move := by
    rintro u v acc u' hR hmove
    obtain @⟨D, σ₀, σ, σ', q, hS, hK, htD, hSp, hb⟩ := hR
    have hK' := hK.move hmove
    cases hmove with
    | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit hd =>
      have htD' : t ∈ D ∪ N ∪ supp z.1 :=
        Finset.mem_union_left _ (Finset.mem_union_left _ htD)
      have hSp' : t ∈ σ₁.pool.dom → StopOk sem Sp (σ₁.tok.val t) := fun ht => by
        rw [hmv.ids.1] at ht
        rw [hmv.tok_of hF.out ht]
        exact hSp ht
      obtain ⟨σ₀₁, σ₁', hm', hS', hp⟩ := hS.move hQt hmv hfit
      have hS'' := hS'.mono hQt (Finset.subset_union_left.trans
        (Finset.subset_union_left (s₁ := D ∪ N) (s₂ := supp z.1)))
      refine ⟨acc, (D ∪ N ∪ supp z.1, σ₁', q'),
        EMove.mk (hS.right.fitsAt (hS.left.fitsAt_iff.1 hF)) hmE hm'
          (hS'.right.fits_iff.2 (hS'.left.fits_iff.1 hfit)) hd, fun e => e, Or.inl ?_⟩
      exact OpenSyncSt.mk hS'' hK' htD' hSp' (by rw [hp]; exact hb)
  bot := by
    rintro _ _ ⟨hS, -, -, -, hb⟩ hbot
    exact hS.atBot (fun z p e => hb.2 ⟨z, p, e⟩) hbot

theorem OpenSync.switch (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z p, (z, p) ∈ Qt D → FunSupports (↑D : Set 𝔸) d ∧
      FunSupports (↑D : Set 𝔸) d' ∧ OpenLe R Sp D (d z) (d' z) p)
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : OpenSync R d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hSp : StopOk sem Sp (σ.tok.val t)) {z : Z} {p : Part 𝔸 W Fml}
    (ht : σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) : PoolLe M sem E D σ σ' q := by
  have hd := (hle _ _ _ (hS.no_inr ht).2)
  have htok := hS.right.tok.trans hS.left.tok.symm
  refine replaceMany ⟨hW, hM, hE, hI, hsem⟩ hK hS.good (hS.right.tbl.trans hS.left.tbl.symm)
    (hS.right.rest.trans hS.left.rest.symm) htok hS.out_eq σ₀.pool.dom ?_ ?_
  · intro a ha
    have hn := FMap.not_mem_dom_iff.mp ha
    rw [hS.left.pool.none_left hn, hS.right.pool.none_left hn]
  · intro a ha
    obtain ⟨⟨b, r⟩, hb⟩ := FMap.mem_dom_iff.1 ha
    obtain ⟨v, hv, he⟩ := hS.left.thr hb
    obtain ⟨w, hw, he'⟩ := hS.right.thr hb
    have eqSp : σ'.stopPost sem a = σ.stopPost sem a := by unfold Cfg.stopPost; rw [htok]
    refine ⟨v, w, r, hv, hw, hS.good.safe _ _ _ hv, eqSp ▸ hS.other.safe _ _ _ hw, ?_⟩
    change v = Tree.bind b (Sum.elim Tree.ret d) at he
    change w = Tree.bind b (Sum.elim Tree.ret d') at he'
    rw [he, he']
    by_cases e : a = t
    · subst a
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans ht))
      rw [Tree.ret_bind, Tree.ret_bind]
      exact hd.2.2.shows.stop_mono hSp.stopPost
    · have eqSp' : σ₀.stopPost sem a = σ.stopPost sem a := by unfold Cfg.stopPost; rw [hS.left.tok]
      rw [← eqSp']
      have hu := (hS.shadow.safe _ _ _ hb).conseq (Q' := syncPost t (fun _ => ∅) a)
        (fun _ _ hu z hz => (e (hu z hz).1).elim) (fun _ => subset_rfl)
      exact (LeS.bind_elim hW hM hE hI hsem (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
        hd.1 hd.2.1 subset_rfl hu (fun _ z _ _ _ hz => (e (hz z rfl).1).elim)).shows

theorem OpenSync.poolLe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D → FunSupports (↑D : Set 𝔸) d ∧
      FunSupports (↑D : Set 𝔸) d' ∧ OpenLe R Sp D (d z) (d' z) p)
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : OpenSync R d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q) (htD : t ∈ D)
    (hSp : StopOk sem Sp (σ.tok.val t)) : PoolLe M sem E D σ σ' q := by
  by_cases hsw : ∃ z p, σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)
  · obtain ⟨z, p, e⟩ := hsw
    exact hS.switch hW hM hE hI hsem hle hK hSp e
  · obtain ⟨h1, h2, h3, h4⟩ := PoolLe.of_until (until_open (M := M) (sem := sem) (E := E)
        (d := d) (d' := d') (t := t) (Sp := Sp) hW hQt)
      (by
        rintro _ _ ⟨hS, -, -, -, -⟩
        exact ⟨rfl, hS.eq_of_empty⟩)
      (by
        rintro _ _ ⟨hS, hK, -, hSp, hb⟩
        obtain ⟨z, p, e⟩ := hb.1 trivial
        obtain ⟨c, hc, -⟩ := hS.left.thr e
        exact ⟨rfl, rfl, hS.switch hW hM hE hI hsem hle hK
          (hSp (FMap.mem_dom_of_eq_some hc)) e⟩)
      (OpenSyncSt.mk hS hK htD (fun _ => hSp) (iff_of_false id hsw))
    exact ⟨h1, h2, h3, h4⟩

theorem OpenSync.one {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)}
    {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p g : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : M.SafeD sem Q Sp D c p)
    (hs : R.ok Sp D (Tree.bind c (Sum.elim Tree.ret d)) p)
    (hs' : R.ok Sp D (Tree.bind c (Sum.elim Tree.ret d')) p)
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} (hSp : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o) g) :
    OpenSync R d d' t
      (fun D' => {e | D ⊆ D' ∧
        Supports (↑D' : Set 𝔸) (Tree.ret e.1 : Tree (thrSigF 𝔸 Fml S).R Z) ∧
        (Sum.inr e.1, e.2) ∈ Q D'})
      D (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o)
      (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d')) p o) g := by
  have hl : PRel (Bnd d) InlRel (Cfg.one T t c p o)
      (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  have hr : PRel (Bnd d') InlRel (Cfg.one T t c p o)
      (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d')) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  refine ⟨⟨hl.fits_iff.1 hF, fun s a p₁ hsa => ?_⟩, hl, hr,
    checked_one hs subset_rfl hSp hF, checked_one hs' subset_rfl hSp (fits_one_iff.1 hF)⟩
  · by_cases hst : s = t
    · subst hst
      rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml (Y ⊕ Z)).pool.val s = some (c, p) from
        FMap.val_single_self _ _] at hsa
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsa)
      have hret : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
          (fun x : Y ⊕ Z => (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z))) :=
        fun π _ x => Tree.smul_ret π x
      have key : M.SafeD sem (syncPost s (fun D' => {e : Z × Part 𝔸 W Fml | D ⊆ D' ∧
          Supports (↑D' : Set 𝔸) (Tree.ret e.1 : Tree (thrSigF 𝔸 Fml S).R Z) ∧
          (Sum.inr e.1, e.2) ∈ Q D'}) s) Sp D (Tree.bind c fun x => Tree.ret x) p :=
        Machine.SafeD.bind hret (Finset.empty_subset D) hc
          fun D' x p' hD hsup hx => Machine.safeD_ret hsup (fun z hz => by
            obtain rfl : x = Sum.inr z := hz
            exact ⟨rfl, hD, Machine.supports_ret_inr.1 hsup, hx⟩)
      rw [Tree.bind_ret] at key
      exact key.conseq (fun _ => subset_rfl) fun D₁ p₂ hp₂ =>
        StopOk.stopPost (σ := Cfg.one T s c p o) (t := s)
          (by rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml (Y ⊕ Z)).tok.val s = o from
            tokOne_val_self s o]; exact hSp) D₁ hp₂
    · rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml (Y ⊕ Z)).pool.val s = none from
        FMap.val_single_of_ne hst _] at hsa
      cases hsa

theorem OpenLe.bind_elim (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.SafeD sem Q Sp D c p)
    (hs : R.ok Sp D (Tree.bind c (Sum.elim Tree.ret d)) p)
    (hs' : R.ok Sp D (Tree.bind c (Sum.elim Tree.ret d')) p)
    (hle : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (Sum.inr z, p') ∈ Q D' → OpenLe R Sp D' (d z) (d' z) p') :
    OpenLe R Sp D (Tree.bind c (Sum.elim Tree.ret d)) (Tree.bind c (Sum.elim Tree.ret d')) p := by
  refine ⟨hs, hs', showsLeS_iff.2 fun E _ D₀ q t T o hD₀ hK hSp hF => ?_⟩
  refine OpenSync.poolLe hW hM hE hI hsem ?_ ?_
    (OpenSync.one (hc.weaken hD₀ hQ hSpm)
      (R.relax hs hD₀ (fun _ _ h => hSpm _ _ h) hSpm)
      (R.relax hs' hD₀ (fun _ _ h => hSpm _ _ h) hSpm) hSp hF)
    (hK.known ((R.advance hs).sup.mono (Finset.coe_subset.2 hD₀))) hK.id
    (by rw [show (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o : Cfg 𝔸 S W Fml Y).tok.val t
      = o from tokOne_val_self t o]; exact hSp)
  · rintro D₁ D₂ h e ⟨hD, hx, hm⟩
    exact ⟨hD.trans h, supports_mono h hx, hQ D₁ D₂ h hm⟩
  · rintro D' z p' ⟨hD, hx, hm⟩
    have e := Finset.coe_subset.2 (hsd.trans (hD₀.trans hD))
    exact ⟨hd.mono e, hd'.mono e, hle D' z p' (hD₀.trans hD) hx hm⟩

theorem OpenLe.bind_right (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.SafeD sem Q Sp D c p)
    (hs : R.ok Sp D (Tree.bind c d) p)
    (hs' : R.ok Sp D (Tree.bind c d') p)
    (hle : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (z, p') ∈ Q D' → OpenLe R Sp D' (d z) (d' z) p') :
    OpenLe R Sp D (Tree.bind c d) (Tree.bind c d') p := by
  have hinr : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun z : Z => (Tree.ret (Sum.inr z) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z))) :=
    fun π _ z => by rw [Tree.smul_ret, Sum.smul_inr]
  have hc₀ : M.SafeD sem (fun D' => {e : (Y ⊕ Z) × Part 𝔸 W Fml | ∃ z, e.1 = Sum.inr z ∧
      (z, e.2) ∈ Q D'}) Sp D (Tree.bind c fun z => Tree.ret (Sum.inr z)) p :=
    Machine.SafeD.bind hinr (Finset.empty_subset D) hc fun D' z p' _ hx hm =>
      Machine.safeD_ret (Machine.supports_ret_inr.2 hx) ⟨z, rfl, hm⟩
  have e : ∀ e : Z → Tree (thrSigF 𝔸 Fml S).R Y,
      Tree.bind (Tree.bind c fun z => Tree.ret (Sum.inr z)) (Sum.elim Tree.ret e) =
        Tree.bind c e := by
    intro e
    rw [Tree.bind_assoc]
    simp only [Tree.ret_bind, Sum.elim_inr]
  have key := OpenLe.bind_elim hW hM hE hI hsem (Q := fun D' => {e : (Y ⊕ Z) × Part 𝔸 W Fml |
      ∃ z, e.1 = Sum.inr z ∧ (z, e.2) ∈ Q D'})
    (fun D₁ D₂ h e ⟨z, ez, hm⟩ => ⟨z, ez, hQ D₁ D₂ h hm⟩) hSpm hd hd' hsd hc₀
    ((e d).symm ▸ hs) ((e d').symm ▸ hs')
    (fun D' z p' hD hx ⟨z', ez, hm⟩ => by
      obtain rfl : z = z' := Sum.inr.inj ez
      exact hle D' z p' hD hx hm)
  rwa [e d, e d'] at key

end SSA.Pool.PoolTraces.Proofs

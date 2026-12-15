module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSync.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSync.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

section Ids

variable {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_ids {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') :
    σ'.pool.dom ∪ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom ∪ N := by
  intro a ha
  have hsm : a = s → a ∈ σ.pool.dom := fun e => e ▸ h.mem_pool
  cases h <;>
    simp only [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setRest, Cfg.setTok,
      Cfg.dropTok, FMap.dom_insert, FMap.dom_erase, Finset.mem_union, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_singleton] at ha ⊢ <;>
    tauto

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_ids {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') : σ'.pool = σ.pool ∧ σ'.out.dom ⊆ σ.out.dom := by
  cases h with
  | quiet _ => exact ⟨rfl, subset_rfl⟩
  | node _ _ => exact ⟨rfl, subset_rfl⟩
  | cont _ _ => exact ⟨rfl, Finset.erase_subset _ _⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_pool_dom {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') : σ'.pool.dom ⊆ σ.pool.dom ∪ B := by
  intro a ha
  have hsm : a = s → a ∈ σ.pool.dom := fun e => e ▸ h.mem_pool
  cases h <;>
    simp only [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setRest, Cfg.setTok,
      Cfg.dropTok, FMap.dom_insert, FMap.dom_erase, Finset.mem_union, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_singleton] at ha ⊢ <;>
    tauto

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_tok_of {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') {t : 𝔸} (ht : t ∉ B) (htp : t ∈ σ'.pool.dom) :
    σ'.tok.val t = σ.tok.val t := by
  cases h with
  | fork _ _ _ _ _ _ _ _ _ =>
    exact FMap.val_insert_of_ne _ (fun e => ht (Finset.mem_singleton.2 e)) _
  | stop _ _ _ _ =>
    exact FMap.val_erase_of_ne _ fun e => (Finset.mem_erase.1 (e ▸ htp)).1 rfl
  | stopRest _ _ _ _ _ =>
    exact FMap.val_erase_of_ne _ fun e => (Finset.mem_erase.1 (e ▸ htp)).1 rfl
  | _ => rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_tok_of {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hd : Disjoint σ.pool.dom σ.out.dom) {t : 𝔸}
    (ht : t ∈ σ.pool.dom) : σ'.tok.val t = σ.tok.val t := by
  cases h with
  | cont ho _ _ =>
    exact FMap.val_erase_of_ne _ fun e =>
      Finset.disjoint_left.1 hd ht (e ▸ FMap.mem_dom_of_eq_some ho)
  | _ => rfl

variable {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}

theorem GoodQ.proof_mono (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (h : GoodQ M sem Qr D σ g)
    (hD : D ⊆ D') : GoodQ M sem Qr D' σ g :=
  ⟨h.fits, fun t c p ht => (h.safe t c p ht).weaken hD (hmono t) (fun _ _ _ _ hq => hq)⟩

end Ids

variable {Y Z : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_head_bnd (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)}
    (ha : a ≠ ⊥) (hr : ∀ z, a ≠ Tree.ret (Sum.inr z)) :
    Head (Bnd d) InlRel a (Tree.bind a (Sum.elim Tree.ret d)) := by
  rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · exact (ha rfl).elim
  · cases x with
    | inl y =>
      rw [Tree.ret_bind]
      exact .ret rfl
    | inr z => exact (hr z rfl).elim
  · rw [Tree.bind_node]
    exact .node fun r => rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_lrel_inl {l l' : MvLbl 𝔸 W Fml Y} {l₀ : MvLbl 𝔸 W Fml (Y ⊕ Z)}
    (h : LRel (fun y z => InlRel z y) l l₀) (h' : LRel InlRel l₀ l') : l' = l := by
  cases h with
  | quiet => cases h'; rfl
  | node l₁ => cases h'; rfl
  | cont t p o hx =>
    obtain rfl := hx
    cases h' with
    | cont _ _ _ hy => rw [Sum.inl.inj hy]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_syncPost_mono {t : 𝔸} {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (s : 𝔸) (D₁ D₂ : Finset 𝔸) (hD : D₁ ⊆ D₂) :
    (syncPost t Qt s D₁ : Set ((Y ⊕ Z) × Part 𝔸 W Fml)) ⊆ syncPost t Qt s D₂ :=
  fun _ he z hz => ⟨(he z hz).1, hQt D₁ D₂ hD (he z hz).2⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

namespace Sync

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' σ₁ : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}

theorem proof_no_inr (hS : Sync M sem d d' t Qt D σ₀ σ σ' g) {s : 𝔸} {z : Z} {p : Part 𝔸 W Fml}
    (hs : σ₀.pool.val s = some (Tree.ret (Sum.inr z), p)) : s = t ∧ (z, p) ∈ Qt D :=
  (hS.shadow.safe s _ p hs).unfold.ret (Sum.inr z) rfl z rfl

theorem proof_mono (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : Sync M sem d d' t Qt D σ₀ σ σ' g)
    (hD : D ⊆ D') : Sync M sem d d' t Qt D' σ₀ σ σ' g :=
  ⟨hS.shadow.proof_mono (proof_syncPost_mono hQt) hD, hS.left, hS.right, Good.mono hS.good hD⟩

theorem proof_ne_inr (hS : Sync M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸}
    {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {p : Part 𝔸 W Fml} (hs : σ₀.pool.val s = some (a, p))
    (z : Z) : a ≠ Tree.ret (Sum.inr z) := by
  rintro rfl
  obtain ⟨rfl, -⟩ := hS.proof_no_inr hs
  exact hnt z p hs

theorem proof_step (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : Sync M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ₁) (hd : Disjoint B D) :
    ∃ σ₀₁ σ₁', Step M sem σ' g s B N σ₁' ∧ Sync M sem d d' t Qt (D ∪ N) σ₀₁ σ₁ σ₁' g := by
  obtain ⟨σ₀₁, hs₀, hR₀⟩ := h.rel hS.left.flip (fun c a p hc ha hcb => by
    obtain ⟨c', hc', hb⟩ := hS.left.thr ha
    obtain rfl : c = c' := (Prod.mk.inj (Option.some.inj (hc.symm.trans hc'))).1
    rw [show c = Tree.bind a (Sum.elim Tree.ret d) from hb] at hcb ⊢
    exact (proof_head_bnd d (fun e => hcb (by rw [e, Tree.bot_bind])) (hS.proof_ne_inr hnt ha)).flip)
  obtain ⟨σ₁', hs', hR'⟩ := hs₀.rel hS.right (fun a c' p ha hc' hab => by
    obtain ⟨c'', hc'', hb⟩ := hS.right.thr ha
    obtain rfl : c' = c'' := (Prod.mk.inj (Option.some.inj (hc'.symm.trans hc''))).1
    rw [show c' = Tree.bind a (Sum.elim Tree.ret d') from hb]
    exact proof_head_bnd d' hab (hS.proof_ne_inr hnt ha))
  exact ⟨σ₀₁, σ₁', hs', hS.shadow.step (proof_syncPost_mono hQt) hs₀ hd, hR₀.flip, hR',
    hS.good.step h hd⟩

theorem proof_move (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : Sync M sem d d' t Qt D σ₀ σ σ' g)
    {l : MvLbl 𝔸 W Fml Y} (h : Move sem σ g l σ₁ g') (hfit : Fits sem σ₁ g') :
    ∃ σ₀₁ σ₁', Move sem σ' g l σ₁' g' ∧ Sync M sem d d' t Qt D σ₀₁ σ₁ σ₁' g' ∧
      σ₀₁.pool = σ₀.pool := by
  obtain ⟨l₀, σ₀₁, hm₀, hR₀, hl₀⟩ := h.rel hS.left.flip
  obtain ⟨l', σ₁', hm', hR', hl'⟩ := hm₀.rel hS.right
  obtain rfl := proof_lrel_inl hl₀ hl'
  exact ⟨σ₀₁, σ₁', hm', ⟨hS.shadow.move (proof_syncPost_mono hQt) hm₀ (hR₀.fits_iff.2 hfit), hR₀.flip,
    hR', hS.good.move h hfit⟩, hm₀.proof_ids.1⟩

theorem proof_atBot (hS : Sync M sem d d' t Qt D σ₀ σ σ' g)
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
    | inr z => exact (hS.proof_ne_inr hnt ha z rfl).elim
  · rw [Tree.bind_node] at hbot'
    exact (Tree.bot_ne_node _ _ hbot').elim

theorem proof_eq_of_empty (hS : Sync M sem d d' t Qt D σ₀ σ σ' g) (he : σ.pool.dom = ∅) : σ' = σ := by
  have hp : σ'.pool = σ.pool := FMap.ext_val (funext fun a => by
    have h0 : σ₀.pool.val a = none := hS.left.pool.none_right
      (FMap.not_mem_dom_iff.1 (by rw [he]; exact Finset.notMem_empty a))
    rw [hS.left.pool.none_left h0, hS.right.pool.none_left h0])
  have ho : σ'.out = σ.out := FMap.ext_val (funext fun a => by
    rcases hS.left.out a with ⟨e, e'⟩ | ⟨x, y, ex, ey, hx, hp⟩
    · rw [e', hS.right.out.none_left e]
    · obtain ⟨y', ey', hx', hp'⟩ := hS.right.out.left ex
      have e1 : y'.1 = y.1 := Sum.inl.inj ((show x.1 = Sum.inl y'.1 from hx').symm.trans hx)
      rw [ey, ey']
      exact congrArg some (Prod.ext e1 (hp'.trans hp.symm)))
  obtain ⟨T, pool, tok, out, rest⟩ := σ
  obtain ⟨T', pool', tok', out', rest'⟩ := σ'
  obtain rfl : T' = T := hS.right.tbl.trans hS.left.tbl.symm
  obtain rfl : tok' = tok := hS.right.tok.trans hS.left.tok.symm
  obtain rfl : rest' = rest := hS.right.rest.trans hS.left.rest.symm
  obtain rfl : pool' = pool := hp
  obtain rfl : out' = out := ho
  rfl

end Sync

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem proof_sync_until (hW : NomSepAlg.W1 𝔸 W) (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) :
    (sys M sem E).Until (sys M sem E) (SyncSt M sem E d d' t Qt Sp False)
      (SyncSt M sem E d d' t Qt Sp True) where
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
        rw [hs.proof_tok_of htB ht]
        exact hSp ((Finset.mem_union.1 (hs.proof_pool_dom ht)).resolve_right htB)
      have hnt : ∀ z p, _ ≠ some (Tree.ret (Sum.inr z), p) := fun z p e => hb.2 ⟨z, p, e⟩
      obtain ⟨σ₀₁, σ₁', hs', hS'⟩ := hS.proof_step hQt hnt hs (hd.mono_right Finset.subset_union_left)
      have hS'' := hS'.proof_mono hQt (Finset.subset_union_left (s₂ := supp z.1))
      refine ⟨(D ∪ N ∪ supp z.1, σ₁', q),
        EStep.mk (hS.right.fitsAt (hS.left.fitsAt_iff.1 hF)) hs' hd, ?_⟩
      by_cases hsw : ∃ z p, σ₀₁.pool.val t = some (Tree.ret (Sum.inr z), p)
      · exact Or.inr (SyncSt.mk hS'' hK' htD' hSp' (iff_of_true trivial hsw))
      · exact Or.inl (SyncSt.mk hS'' hK' htD' hSp' (iff_of_false id hsw))
  move := by
    rintro u v acc u' hR hmove
    obtain @⟨D, σ₀, σ, σ', q, hS, hK, htD, hSp, hb⟩ := hR
    have hK' := hK.move hmove
    cases hmove with
    | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit hd =>
      have htD' : t ∈ D ∪ N ∪ supp z.1 :=
        Finset.mem_union_left _ (Finset.mem_union_left _ htD)
      have hSp' : t ∈ σ₁.pool.dom → StopOk sem Sp (σ₁.tok.val t) := fun ht => by
        rw [hmv.proof_ids.1] at ht
        rw [hmv.proof_tok_of hF.out ht]
        exact hSp ht
      obtain ⟨σ₀₁, σ₁', hm', hS', hp⟩ := hS.proof_move hQt hmv hfit
      have hS'' := hS'.proof_mono hQt (Finset.subset_union_left.trans
        (Finset.subset_union_left (s₁ := D ∪ N) (s₂ := supp z.1)))
      refine ⟨acc, (D ∪ N ∪ supp z.1, σ₁', q'),
        EMove.mk (hS.right.fitsAt (hS.left.fitsAt_iff.1 hF)) hmE hm'
          (hS'.right.fits_iff.2 (hS'.left.fits_iff.1 hfit)) hd, fun e => e, Or.inl ?_⟩
      exact SyncSt.mk hS'' hK' htD' hSp' (by rw [hp]; exact hb)
  bot := by
    rintro _ _ ⟨hS, -, -, -, hb⟩ hbot
    exact hS.proof_atBot (fun z p e => hb.2 ⟨z, p, e⟩) hbot

theorem proof_safeD_inl {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (h : M.SafeD sem (fun _ => Set.univ) Sp D c p) (t s : 𝔸) :
    M.SafeD sem (syncPost (Y := Y) (Z := Z) t (fun _ => ∅) s) Sp D
      (Tree.bind c fun y => Tree.ret (Sum.inl y)) p := by
  have hd : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun y : Y => (Tree.ret (Sum.inl y) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z))) :=
    fun π _ y => by rw [Tree.smul_ret, Sum.smul_inl]
  refine Machine.SafeD.bind (Q' := syncPost t (fun _ => ∅) s) hd (Finset.empty_subset D) h
    fun D' y p' _ hsup _ => ?_
  exact Machine.safeD_ret (Machine.supports_ret_inl.2 hsup) (fun z hz => by cases hz)

theorem Sync.proof_poolLe_none (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)}
    {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : Sync M sem d d' t (fun _ => ∅) D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (htD : t ∈ D) : PoolLe M sem E D σ σ' q := by
  obtain ⟨h1, h2, h3, h4⟩ := PoolLe.of_until
    (proof_sync_until (M := M) (sem := sem) (E := E) (d := d) (d' := d') (t := t)
      (Qt := fun _ => ∅) (Sp := fun _ => ∅) hW (fun _ _ _ => subset_rfl))
    (by
      rintro _ _ ⟨hS, -, -, -, -⟩
      exact ⟨rfl, hS.proof_eq_of_empty⟩)
    (by
      rintro _ _ ⟨hS, -, -, -, hb⟩
      obtain ⟨z, p, e⟩ := hb.1 trivial
      exact (hS.proof_no_inr e).2.elim)
    (SyncSt.mk hS hK htD (fun _ => stopOk_empty _)
      (iff_of_false id fun ⟨z, p, e⟩ => (hS.proof_no_inr e).2))
  exact ⟨h1, h2, h3, h4⟩

theorem Sync.proof_switch (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeS M sem Sp D (d z) (d' z) p)
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : Sync M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hSp : StopOk sem Sp (σ.tok.val t)) {z : Z} {p : Part 𝔸 W Fml}
    (ht : σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) : PoolLe M sem E D σ σ' q := by
  have hz : LeS M sem Sp D (d z) (d' z) p := hle D z p (hS.proof_no_inr ht).2
  -- the thread in the two pools
  obtain ⟨c, hc, hbc⟩ := hS.left.thr ht
  obtain rfl : c = d z := by
    rw [show c = Tree.bind (Tree.ret (Sum.inr z)) (Sum.elim Tree.ret d) from hbc, Tree.ret_bind]
    rfl
  obtain ⟨c', hc', hbc'⟩ := hS.right.thr ht
  obtain rfl : c' = d' z := by
    rw [show c' = Tree.bind (Tree.ret (Sum.inr z)) (Sum.elim Tree.ret d') from hbc', Tree.ret_bind]
    rfl
  -- (P3)
  have htD : t ∈ D := (Cfg.supports_thr hK.pool hc).1
  have h3 : PoolLe M sem E D σ (σ.setThr t (d' z) p) q := hz.poolLe hW hM hE hI hsem
    (Finset.Subset.refl _) hc hK hS.good hSp
  -- the pool after goes on with `d'`
  have hG' : Good M sem D (σ.setThr t (d' z) p) (E.part q) := hS.good.setThr hc hz.safe'
    (Finset.Subset.refl _) hSp
  have hl : PRel (Bnd d) InlRel
      (σ₀.setThr t (Tree.bind (d' z) fun y => Tree.ret (Sum.inl y)) p) (σ.setThr t (d' z) p) := by
    refine hS.left.setThr t ?_ p
    show d' z = Tree.bind (Tree.bind (d' z) fun y => Tree.ret (Sum.inl y)) (Sum.elim Tree.ret d)
    rw [Tree.bind_assoc]
    simp only [Tree.ret_bind, Sum.elim_inl]
    exact (Tree.bind_ret _).symm
  have hr : PRel (Bnd d') InlRel
      (σ₀.setThr t (Tree.bind (d' z) fun y => Tree.ret (Sum.inl y)) p) σ' := by
    have := hS.right.setThr t (c := Tree.bind (d' z) fun y => Tree.ret (Sum.inl y))
      (c' := d' z) (by
        show d' z = Tree.bind (Tree.bind (d' z) fun y => Tree.ret (Sum.inl y))
          (Sum.elim Tree.ret d')
        rw [Tree.bind_assoc]
        simp only [Tree.ret_bind, Sum.elim_inl]
        exact (Tree.bind_ret _).symm) p
    rwa [Cfg.setThr_self hc'] at this
  refine h3.trans (Sync.proof_poolLe_none hW (t := t) (σ₀ := σ₀.setThr t (Tree.bind (d' z) fun y =>
    Tree.ret (Sum.inl y)) p) ⟨⟨hl.fits_iff.1 hG'.fits, fun s a p₁ hs => ?_⟩, hl, hr, hG'⟩
    (hK.setThr hc hz.safe'.supports) htD)
  · show M.SafeD sem (syncPost t (fun _ => ∅) s) (σ₀.stopPost sem s) D a p₁
    by_cases hst : s = t
    · subst hst
      rw [show (σ₀.setThr s (Tree.bind (d' z) fun y => Tree.ret (Sum.inl y)) p).pool.val s =
        some (Tree.bind (d' z) fun y => Tree.ret (Sum.inl y), p) from
        FMap.val_insert_self _ _ _] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact (proof_safeD_inl hz.safe' s s).conseq (fun _ => subset_rfl) fun D₁ p₂ hp₂ =>
        StopOk.stopPost (σ := σ₀) (by rw [← hS.left.tok]; exact hSp) D₁ hp₂
    · rw [show (σ₀.setThr t (Tree.bind (d' z) fun y => Tree.ret (Sum.inl y)) p).pool.val s =
        σ₀.pool.val s from FMap.val_insert_of_ne _ hst _] at hs
      exact (hS.shadow.safe s a p₁ hs).conseq
        (fun _ _ he z hz => (hst (he z hz).1).elim) (fun _ => subset_rfl)

theorem Sync.proof_poolLe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeS M sem Sp D (d z) (d' z) p)
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : Sync M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q) (htD : t ∈ D)
    (hSp : StopOk sem Sp (σ.tok.val t)) : PoolLe M sem E D σ σ' q := by
  by_cases hsw : ∃ z p, σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)
  · obtain ⟨z, p, e⟩ := hsw
    exact hS.proof_switch hW hM hE hI hsem hle hK hSp e
  · obtain ⟨h1, h2, h3, h4⟩ := PoolLe.of_until (proof_sync_until (M := M) (sem := sem) (E := E)
        (d := d) (d' := d') (t := t) (Sp := Sp) hW hQt)
      (by
        rintro _ _ ⟨hS, -, -, -, -⟩
        exact ⟨rfl, hS.proof_eq_of_empty⟩)
      (by
        rintro _ _ ⟨hS, hK, -, hSp, hb⟩
        obtain ⟨z, p, e⟩ := hb.1 trivial
        obtain ⟨c, hc, -⟩ := hS.left.thr e
        exact ⟨rfl, rfl, hS.proof_switch hW hM hE hI hsem hle hK
          (hSp (FMap.mem_dom_of_eq_some hc)) e⟩)
      (SyncSt.mk hS hK htD (fun _ => hSp) (iff_of_false id hsw))
    exact ⟨h1, h2, h3, h4⟩

end Pool

end SSA

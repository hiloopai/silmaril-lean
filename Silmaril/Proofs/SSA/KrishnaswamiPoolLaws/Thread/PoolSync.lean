module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolSync.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSync.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

variable {Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem IsInl.proof_ne_inr {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} (h : IsInl a) (z : Z) :
    a ≠ Tree.ret (Sum.inr z) := by
  obtain ⟨x, rfl⟩ := h
  rcases Tree.cases x with rfl | ⟨y, rfl⟩ | ⟨α, κ, rfl⟩
  · rw [Tree.bot_bind]
    exact Tree.bot_ne_ret _
  · rw [Tree.ret_bind]
    exact fun e => by cases Tree.ret_inj e
  · rw [Tree.bind_node]
    exact fun e => Tree.ret_ne_node _ _ _ e.symm

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem IsInl.proof_head {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} (h : IsInl a) (ha : a ≠ ⊥) :
    Head (fun c c' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z) => c' = c ∧ IsInl c) Eq a a := by
  obtain ⟨x, rfl⟩ := h
  rcases Tree.cases x with rfl | ⟨y, rfl⟩ | ⟨α, κ, rfl⟩
  · exact (ha (Tree.bot_bind _)).elim
  · rw [Tree.ret_bind]
    exact .ret rfl
  · rw [Tree.bind_node]
    exact .node fun r => ⟨rfl, κ r, rfl⟩

section GoodM

variable {Qr : 𝔸 → Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ₀ σ₀₁ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {g g' : Part 𝔸 W Fml}

theorem GoodM.proof_mono (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (h : GoodM M sem Qr D σ₀ g)
    (hD : D ⊆ D') : GoodM M sem Qr D' σ₀ g :=
  ⟨h.fits, fun s a p hs => (h.safe s a p hs).imp id fun hsafe =>
    hsafe.weaken hD (hmono s) (fun _ _ _ _ hq => hq)⟩

theorem GoodM.proof_step {s : 𝔸} {B N : Finset 𝔸}
    (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodM M sem Qr D σ₀ g)
    (h : Step M sem σ₀ g s B N σ₀₁) (hd : Disjoint B D) : GoodM M sem Qr (D ∪ N) σ₀₁ g := by
  obtain ⟨z, hF⟩ := hG.fits
  obtain ⟨⟨a, p⟩, hsa⟩ := FMap.mem_dom_iff.1 h.mem_pool
  have hsp := Split.start hsa fun hm =>
    Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hsa) hm
  obtain ⟨g₁, hside⟩ := hsp.side_exists hF.prod
  have hF₁ := hsp.fitsAt_left hside hF
  have hs₁ : (Cfg.one σ₀.toTbl s a p (σ₀.tok.val s)).pool.val s = some (a, p) :=
    FMap.val_single_self _ _
  obtain ⟨σ₁', hs', hsp'⟩ := h.split_left hsp hside hF hs₁
  have key : ∀ s' a' p', σ₁'.pool.val s' = some (a', p') →
      IsInl a' ∨ M.SafeDRev sem (Qr s') (σ₁'.stopPost sem s') (D ∪ N) a' p' := by
    intro s' a' p' h'
    rcases hG.safe s a p hsa with hin | hsafe
    · have hR : PRel (fun c c' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z) => c' = c ∧ IsInl c) Eq
          (Cfg.one σ₀.toTbl s a p (σ₀.tok.val s)) (Cfg.one σ₀.toTbl s a p (σ₀.tok.val s)) :=
        ⟨rfl, rfl, MRel.single s ⟨⟨rfl, hin⟩, rfl⟩, MRel.empty, rfl⟩
      obtain ⟨τ', -, hR'⟩ := hs'.rel hR fun c c' p₁ hc hc' hcb => by
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hs₁.symm.trans hc))
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hs₁.symm.trans hc'))
        exact hin.proof_head hcb
      obtain ⟨c', -, -, hc⟩ := hR'.thr h'
      exact Or.inl hc
    · have hG₁ : GoodQRev M sem Qr D (Cfg.one σ₀.toTbl s a p (σ₀.tok.val s)) g₁ := by
        refine ⟨⟨z, hF₁⟩, fun s'' c'' p'' h'' => ?_⟩
        by_cases e : s'' = s
        · subst e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs₁.symm.trans h''))
          refine hsafe.conseq (fun _ => subset_rfl) fun _ q hq => ?_
          obtain ⟨Q, hQ, hq⟩ := hq
          refine ⟨Q, ?_, hq⟩
          rw [show (Cfg.one σ₀.toTbl s'' a p (σ₀.tok.val s'')).tok.val s'' = σ₀.tok.val s'' from
            tokOne_val_self _ _]
          exact hQ
        · rw [show (Cfg.one σ₀.toTbl s a p (σ₀.tok.val s)).pool.val s'' = none from
            FMap.val_single_of_ne e _] at h''
          cases h''
      exact Or.inr ((hG₁.step hmono hs' hd).safe s' a' p' h')
  refine ⟨h.fits hG.fits, fun s' a' p' h' => ?_⟩
  rcases hsp'.pool.cases h' with ⟨h₁, -⟩ | ⟨h₂, -⟩
  · refine (key s' a' p' h₁).imp id fun hs => hs.conseq (fun _ => subset_rfl) fun _ q hq => ?_
    obtain ⟨Q, hQ, hq⟩ := hq
    refine ⟨Q, ?_, hq⟩
    rw [← hsp'.tok_left (FMap.mem_dom_of_eq_some h₁)]
    exact hQ
  · refine (hG.safe s' a' p' (hsp.pool.right h₂)).imp id fun hs =>
      hs.weaken Finset.subset_union_left (hmono _) fun _ _ _ q hq => ?_
    obtain ⟨Q, hQ, hq⟩ := hq
    refine ⟨Q, ?_, hq⟩
    rw [← hsp'.tok_right (FMap.mem_dom_of_eq_some h₂), hsp.tok_right (FMap.mem_dom_of_eq_some h₂)]
    exact hQ

theorem GoodM.proof_move {l : MvLbl 𝔸 W Fml (Y ⊕ Z)}
    (hmono : ∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) (hG : GoodM M sem Qr D σ₀ g)
    (h : Move sem σ₀ g l σ₀₁ g') (hfit : Fits sem σ₀₁ g') : GoodM M sem Qr D σ₀₁ g' := by
  cases h with
  | quiet _ => exact ⟨hfit, hG.safe⟩
  | node hact hnew => exact ⟨hfit, fun s c p hsp => hG.safe s c p hsp⟩
  | @cont _ t x p p' ho _ _ =>
    obtain ⟨z, hF⟩ := hG.fits
    refine ⟨hfit, fun s c p₁ hsp => (hG.safe s c p₁ hsp).imp id fun hs =>
      hs.weaken (Finset.Subset.refl _) (hmono _) ?_⟩
    rintro D₁ _ _ q ⟨Q, hQ, hq⟩
    have hst : s ≠ t := fun e => Finset.disjoint_left.1 hF.out
      (FMap.mem_dom_of_eq_some hsp) (e ▸ FMap.mem_dom_of_eq_some ho)
    exact ⟨Q, (FMap.val_erase_of_ne σ₀.tok hst).trans hQ, hq⟩

end GoodM

namespace SyncM

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' σ₁ : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}

theorem proof_no_inr (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g) {s : 𝔸} {z : Z} {p : Part 𝔸 W Fml}
    (hs : σ₀.pool.val s = some (Tree.ret (Sum.inr z), p)) : s = t ∧ (z, p) ∈ Qt D := by
  rcases hS.shadow.safe s _ p hs with hin | hsafe
  · exact (hin.proof_ne_inr z rfl).elim
  · exact hsafe.unfold.ret (Sum.inr z) rfl z rfl

theorem proof_mono (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g)
    (hD : D ⊆ D') : SyncM M sem d d' t Qt D' σ₀ σ σ' g :=
  ⟨hS.shadow.proof_mono (syncPost_mono hQt) hD, hS.left, hS.right⟩

theorem proof_ne_inr (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸}
    {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {p : Part 𝔸 W Fml} (hs : σ₀.pool.val s = some (a, p))
    (z : Z) : a ≠ Tree.ret (Sum.inr z) := by
  rintro rfl
  obtain ⟨rfl, -⟩ := hS.proof_no_inr hs
  exact hnt z p hs

theorem proof_step (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g)
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ₁) (hd : Disjoint B D) :
    ∃ σ₀₁ σ₁', Step M sem σ' g s B N σ₁' ∧ SyncM M sem d d' t Qt (D ∪ N) σ₀₁ σ₁ σ₁' g := by
  obtain ⟨σ₀₁, hs₀, hR₀⟩ := h.rel hS.left.flip (fun c a p hc ha hcb => by
    obtain ⟨c', hc', hb⟩ := hS.left.thr ha
    obtain rfl : c = c' := (Prod.mk.inj (Option.some.inj (hc.symm.trans hc'))).1
    rw [show c = Tree.bind a (Sum.elim Tree.ret d) from hb] at hcb ⊢
    exact (head_bnd d (fun e => hcb (by rw [e, Tree.bot_bind])) (hS.proof_ne_inr hnt ha)).flip)
  obtain ⟨σ₁', hs', hR'⟩ := hs₀.rel hS.right (fun a c' p ha hc' hab => by
    obtain ⟨c'', hc'', hb⟩ := hS.right.thr ha
    obtain rfl : c' = c'' := (Prod.mk.inj (Option.some.inj (hc'.symm.trans hc''))).1
    rw [show c' = Tree.bind a (Sum.elim Tree.ret d') from hb]
    exact head_bnd d' hab (hS.proof_ne_inr hnt ha))
  exact ⟨σ₀₁, σ₁', hs', hS.shadow.proof_step (syncPost_mono hQt) hs₀ hd, hR₀.flip, hR'⟩

theorem proof_move (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g)
    {l : MvLbl 𝔸 W Fml Y} (h : Move sem σ g l σ₁ g') (hfit : Fits sem σ₁ g') :
    ∃ σ₀₁ σ₁', Move sem σ' g l σ₁' g' ∧ SyncM M sem d d' t Qt D σ₀₁ σ₁ σ₁' g' ∧
      σ₀₁.pool = σ₀.pool := by
  obtain ⟨l₀, σ₀₁, hm₀, hR₀, hl₀⟩ := h.rel hS.left.flip
  obtain ⟨l', σ₁', hm', hR', hl'⟩ := hm₀.rel hS.right
  obtain rfl := lrel_inl hl₀ hl'
  exact ⟨σ₀₁, σ₁', hm', ⟨hS.shadow.proof_move (syncPost_mono hQt) hm₀ (hR₀.fits_iff.2 hfit), hR₀.flip,
    hR'⟩, hm₀.ids.1⟩

theorem proof_atBot (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g)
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

theorem proof_eq_of_empty (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g) (he : σ.pool.dom = ∅) : σ' = σ := by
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

end SyncM

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {J : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}

theorem proof_sync_untilM (hW : NomSepAlg.W1 𝔸 W) (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hJ : ∀ u u', J u → (sys M sem E).tr u u' → J u') :
    (sys M sem E).Until (sys M sem E) (SyncStM M sem E d d' t Qt Sp J False)
      (SyncStM M sem E d d' t Qt Sp J True) where
  step := by
    rintro u v u' hR hstep
    obtain @⟨D, σ₀, σ, σ', q, hS, hK, htD, hSp, hb, hj⟩ := hR
    have hj' := hJ _ _ hj (Or.inl hstep)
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
      obtain ⟨σ₀₁, σ₁', hs', hS'⟩ := hS.proof_step hQt hnt hs (hd.mono_right Finset.subset_union_left)
      have hS'' := hS'.proof_mono hQt (Finset.subset_union_left (s₂ := supp z.1))
      refine ⟨(D ∪ N ∪ supp z.1, σ₁', q),
        EStep.mk (hS.right.fitsAt (hS.left.fitsAt_iff.1 hF)) hs' hd, ?_⟩
      by_cases hsw : ∃ z p, σ₀₁.pool.val t = some (Tree.ret (Sum.inr z), p)
      · exact Or.inr (SyncStM.mk hS'' hK' htD' hSp' (iff_of_true trivial hsw) hj')
      · exact Or.inl (SyncStM.mk hS'' hK' htD' hSp' (iff_of_false id hsw) hj')
  move := by
    rintro u v acc u' hR hmove
    obtain @⟨D, σ₀, σ, σ', q, hS, hK, htD, hSp, hb, hj⟩ := hR
    have hj' := hJ _ _ hj (Or.inr ⟨acc, hmove⟩)
    have hK' := hK.move hmove
    cases hmove with
    | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit hd =>
      have htD' : t ∈ D ∪ N ∪ supp z.1 :=
        Finset.mem_union_left _ (Finset.mem_union_left _ htD)
      have hSp' : t ∈ σ₁.pool.dom → StopOk sem Sp (σ₁.tok.val t) := fun ht => by
        rw [hmv.ids.1] at ht
        rw [hmv.tok_of hF.out ht]
        exact hSp ht
      obtain ⟨σ₀₁, σ₁', hm', hS', hp⟩ := hS.proof_move hQt hmv hfit
      have hS'' := hS'.proof_mono hQt (Finset.subset_union_left.trans
        (Finset.subset_union_left (s₁ := D ∪ N) (s₂ := supp z.1)))
      refine ⟨acc, (D ∪ N ∪ supp z.1, σ₁', q'),
        EMove.mk (hS.right.fitsAt (hS.left.fitsAt_iff.1 hF)) hmE hm'
          (hS'.right.fits_iff.2 (hS'.left.fits_iff.1 hfit)) hd, fun e => e, Or.inl ?_⟩
      exact SyncStM.mk hS'' hK' htD' hSp' (by rw [hp]; exact hb) hj'
  bot := by
    rintro _ _ ⟨hS, -, -, -, hb, -⟩ hbot
    exact hS.proof_atBot (fun z p e => hb.2 ⟨z, p, e⟩) hbot

theorem SyncM.proof_poolLe_none (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)}
    {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : SyncM M sem d d' t (fun _ => ∅) D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (htD : t ∈ D) : PoolLe M sem E D σ σ' q := by
  obtain ⟨h1, h2, h3, h4⟩ := PoolLe.of_until
    (proof_sync_untilM (M := M) (sem := sem) (E := E) (d := d) (d' := d') (t := t)
      (Qt := fun _ => ∅) (Sp := fun _ => ∅) (J := fun _ => True) hW (fun _ _ _ => subset_rfl)
      (fun _ _ _ _ => trivial))
    (by
      rintro _ _ ⟨hS, -, -, -, -, -⟩
      exact ⟨rfl, hS.proof_eq_of_empty⟩)
    (by
      rintro _ _ ⟨hS, -, -, -, hb, -⟩
      obtain ⟨z, p, e⟩ := hb.1 trivial
      exact (hS.proof_no_inr e).2.elim)
    (SyncStM.mk hS hK htD (fun _ => stopOk_empty _)
      (iff_of_false id fun ⟨z, p, e⟩ => (hS.proof_no_inr e).2) trivial)
  exact ⟨h1, h2, h3, h4⟩

theorem SyncM.proof_switch (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z p, (z, p) ∈ Qt D →
      ShowsLeS M sem Sp D (d z) (d' z) p ∧ Supports (↑D : Set 𝔸) (d' z))
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hG : Sound M sem E (D, σ, q))
    (hSp : StopOk sem Sp (σ.tok.val t)) {z : Z} {p : Part 𝔸 W Fml}
    (ht : σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) : PoolLe M sem E D σ σ' q := by
  obtain ⟨hz, hzs⟩ := hle D z p (hS.proof_no_inr ht).2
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
  have h3 : PoolLe M sem E D σ (σ.setThr t (d' z) p) q := hz.poolLe hW hM hE hI hsem hzs
    (Finset.Subset.refl _) hc hK hG hSp
  -- the pool after goes on with `d'`
  have hfit' : Fits sem (σ.setThr t (d' z) p) (E.part q) := by
    obtain ⟨g₁, -, -, hrest⟩ := replace_start hc hG.here.fits
    exact (hrest (d' z)).2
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
  refine h3.trans (SyncM.proof_poolLe_none hW (t := t) (σ₀ := σ₀.setThr t (Tree.bind (d' z) fun y =>
    Tree.ret (Sum.inl y)) p) ⟨⟨hl.fits_iff.1 hfit', fun s a p₁ hs => ?_⟩, hl, hr⟩
    (hK.setThr hc hzs) htD)
  by_cases hst : s = t
  · subst hst
    rw [show (σ₀.setThr s (Tree.bind (d' z) fun y => Tree.ret (Sum.inl y)) p).pool.val s =
      some (Tree.bind (d' z) fun y => Tree.ret (Sum.inl y), p) from
      FMap.val_insert_self _ _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact Or.inl ⟨d' z, rfl⟩
  · rw [show (σ₀.setThr t (Tree.bind (d' z) fun y => Tree.ret (Sum.inl y)) p).pool.val s =
      σ₀.pool.val s from FMap.val_insert_of_ne _ hst _] at hs
    exact (hS.shadow.safe s a p₁ hs).imp id fun h =>
      h.conseq (fun _ _ he z hz => (hst (he z hz).1).elim) (fun _ => subset_rfl)

theorem SyncM.proof_poolLe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D →
      ShowsLeS M sem Sp D (d z) (d' z) p ∧ Supports (↑D : Set 𝔸) (d' z))
    {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q) (htD : t ∈ D)
    (hG : Sound M sem E (D, σ, q))
    (hSp : StopOk sem Sp (σ.tok.val t)) : PoolLe M sem E D σ σ' q := by
  by_cases hsw : ∃ z p, σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)
  · obtain ⟨z, p, e⟩ := hsw
    exact hS.proof_switch hW hM hE hI hsem hle hK hG hSp e
  · obtain ⟨h1, h2, h3, h4⟩ := PoolLe.of_until (proof_sync_untilM (M := M) (sem := sem) (E := E)
        (d := d) (d' := d') (t := t) (Sp := Sp) (J := Sound M sem E) hW hQt
        (fun _ _ h ht => h.tr ht))
      (by
        rintro _ _ ⟨hS, -, -, -, -, -⟩
        exact ⟨rfl, hS.proof_eq_of_empty⟩)
      (by
        rintro _ _ ⟨hS, hK, -, hSp, hb, hj⟩
        obtain ⟨z, p, e⟩ := hb.1 trivial
        obtain ⟨c, hc, -⟩ := hS.left.thr e
        exact ⟨rfl, rfl, hS.proof_switch hW hM hE hI hsem hle hK hj
          (hSp (FMap.mem_dom_of_eq_some hc)) e⟩)
      (SyncStM.mk hS hK htD (fun _ => hSp) (iff_of_false id hsw) hG)
    exact ⟨h1, h2, h3, h4⟩

end Pool

end SSA

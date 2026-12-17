module

public import Silmaril.SSA.KrishnaswamiPoolColours.Thread.PoolColours.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolColours.lean
   Revision e274cab7fdcc7258dbd1e2fc2fb546ba56e51269. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

/-! ## Lists side by side -/

theorem proof_forall₂_of_mem {α β : Type*} {R : α → β → Prop} :
    ∀ L : List α, (∀ e ∈ L, ∃ e', R e e') → ∃ L' : List β, List.Forall₂ R L L'
  | [], _ => ⟨[], .nil⟩
  | e :: L, h => by
    obtain ⟨e', he'⟩ := h e List.mem_cons_self
    obtain ⟨L', hL'⟩ := proof_forall₂_of_mem L fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨e' :: L', .cons he' hL'⟩

theorem proof_forall₂_exists_left {α β : Type*} {R : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ R L L') {e : α} (he : e ∈ L) : ∃ e' ∈ L', R e e' := by
  induction h with
  | nil => exact (List.not_mem_nil he).elim
  | @cons a b l l' hab _ ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨b, List.mem_cons_self, hab⟩
    · obtain ⟨e', he', h'⟩ := ih he
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

theorem proof_forall₂_exists_right {α β : Type*} {R : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ R L L') {e' : β} (he : e' ∈ L') : ∃ e ∈ L, R e e' := by
  induction h with
  | nil => exact (List.not_mem_nil he).elim
  | @cons a b l l' hab _ ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨e, he, h'⟩ := ih he
      exact ⟨e, List.mem_cons_of_mem _ he, h'⟩

theorem proof_forall₂_dropLast {α β : Type*} {R : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ R L L') : List.Forall₂ R L.dropLast L'.dropLast := by
  induction h with
  | nil => exact .nil
  | @cons a b l l' hab h ih =>
    cases h with
    | nil => exact .nil
    | cons _ _ => exact .cons hab ih

theorem proof_forall₂_pairwise {α β : Type*} {R : α → β → Prop} {P : α → α → Prop}
    {P' : β → β → Prop} {L : List α} {L' : List β} (h : List.Forall₂ R L L') (hP : L.Pairwise P)
    (hR : ∀ a b a' b', a ∈ L → b ∈ L → R a a' → R b b' → P a b → P' a' b') : L'.Pairwise P' := by
  induction h with
  | nil => exact .nil
  | @cons a a' l l' haa' hll ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hP
    refine List.pairwise_cons.2 ⟨fun b' hb' => ?_, ih h2 fun x y x' y' hx hy =>
      hR x y x' y' (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, hbb'⟩ := proof_forall₂_exists_right hll hb'
    exact hR a b a' b' List.mem_cons_self (List.mem_cons_of_mem _ hb) haa' hbb' (h1 b hb)

theorem proof_mem_dropLast_or {α : Type*} {L : List α} {e : α} (he : e ∈ L) :
    e ∈ L.dropLast ∨ e ∈ L.getLast? := by
  have hne : L ≠ [] := List.ne_nil_of_mem he
  rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton] at he
  rcases he with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [Option.mem_def, List.getLast?_eq_some_getLast hne, h])

/-! ## A step of a thread, and the other threads -/

section StepThr

variable {X : Type u} {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
  {B N : Finset 𝔸}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem Step.proof_eq_ret (h : Step M sem σ g s B N σ') {x : X} {p : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (Tree.ret x, p)) : B = ∅ ∧ σ' = (σ.dropThr s).putOut s x p := by
  have bad : ∀ {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
      {p' : Part 𝔸 W Fml}, σ.pool.val s ≠ some (Tree.node a κ, p') := fun h' =>
    Tree.ret_ne_node _ _ _ (congrArg Prod.fst (Option.some.inj (hs.symm.trans h')))
  cases h with
  | ret hs' =>
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))
    obtain rfl := Tree.ret_inj h1
    exact ⟨rfl, rfl⟩
  | base h1 => exact (bad h1).elim
  | fork h1 => exact (bad h1).elim
  | stop h1 => exact (bad h1).elim
  | stopRest h1 => exact (bad h1).elim
  | join h1 => exact (bad h1).elim
  | detach h1 => exact (bad h1).elim
  | newlock h1 => exact (bad h1).elim
  | acquire h1 => exact (bad h1).elim
  | release h1 => exact (bad h1).elim
  | destroy h1 => exact (bad h1).elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem Step.proof_pool_val_of_ne (h : Step M sem σ g s B N σ') {a : 𝔸} (ha : a ≠ s) (haB : a ∉ B) :
    σ'.pool.val a = σ.pool.val a := by
  cases h <;> simp_all [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setRest,
    Cfg.setTok, Cfg.dropTok]

end StepThr

/-! ## One transition of a reading, with its data -/

section Data

variable {Z : Type u} {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q q' : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
  {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}

theorem proof_rsplit_step_data (hW : NomSepAlg.W1 𝔸 W)
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hret : ∀ y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hthr : ∀ c p, σ₂.pool.val s = some (c, p) →
      (∀ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y),
        c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none) ∧ Supports (↑D : Set 𝔸) c) :
    ∃ σ₁' ρ₁' σ₂' g₁',
      (W3r M sem E d).joined.step (D, σ₁, (σ₂, g₁, q))
        (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q) (D ∪ N ∪ supp z.1, ρ₁', (σ₂', g₁', q)) ∧
      σ₁'.pool.dom ⊆ σ₁.pool.dom ∪ B ∧
      σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ σ₁.pool.dom ∪ σ₁.out.dom ∪ N ∧
      FitsAt sem σ₁ g₁ z ∧
      ((s ∈ σ₁.pool.dom ∧ σ₂' = σ₂ ∧ g₁' = g₁ ∧ Step M sem σ₁ g₁ s B N σ₁') ∨
        (s ∉ σ₁.pool.dom ∧ σ₁'.pool = σ₁.pool ∧
          ∃ (l : MvLbl 𝔸 W Fml Z) (l₀ : MvLbl 𝔸 W Fml Y), LRel NoRes l l₀ ∧
            BsThr M sem E (σ₂, g₁, q) B N l₀ (σ₂', g₁', q) ∧ Move sem σ₁ g₁ l σ₁' g₁')) := by
  have hfit' : Fits sem σ' (E.part q) := hs.fits ⟨z, hF⟩
  have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
  obtain ⟨⟨c, p⟩, hsc⟩ := FMap.mem_dom_iff.1 hs.mem_pool
  rcases hsp.pool.cases hsc with ⟨hs₁, -⟩ | ⟨hs₂, hs₁n⟩
  · -- a thread of the first pool
    obtain ⟨a, ha, hca⟩ := hP.thr' hs₁
    have hnr : ∀ y, a ≠ Tree.ret y := fun y e => hret y p (e ▸ ha)
    obtain ⟨ρ₁', hs', hsp'⟩ := hs.split_left hsp hside hF hs₁
    obtain ⟨σ₁', hsZ, hP'⟩ := hs'.rel hP.flip (fun c₀ a₀ p₀ hc₀ ha₀ hcb => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hc₀.symm.trans hs₁))
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ha₀.symm.trans ha))
      rw [show c₀ = Tree.bind a₀ d from hca] at hcb ⊢
      exact (head_cont d (fun e => hcb (by rw [e, Tree.bot_bind])) hnr).flip)
    exact ⟨σ₁', ρ₁', σ₂, g₁, Or.inl (EStep.mk hF₁ hsZ hd), hP'.flip,
      JRel.mk hsp' hside hfit' (Finset.Subset.refl _)
        (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
      hsZ.pool_dom, hsZ.ids, hF₁,
      Or.inl ⟨FMap.mem_dom_of_eq_some ha, rfl, rfl, hsZ⟩⟩
  · -- a thread of the pool beside `E`
    obtain ⟨hnf, hsup⟩ := hthr c p hs₂
    obtain ⟨σ₂', g₁', l, ρ₁', hb, hside', hmv, hsp'⟩ :=
      hs.split_right_of hW hsp hside hF hnf hsup (hd.mono_right Finset.subset_union_left) hs₂
    obtain ⟨l', σ₁', hmZ, hP', hl⟩ := hmv.rel hP.flip
    obtain ⟨z', hF'⟩ := hfit'
    have hn : s ∉ σ₁.pool.dom := fun hm => by
      rw [← hP.pool.dom_eq] at hm
      exact FMap.not_mem_dom_iff.2 hs₁n hm
    refine ⟨σ₁', ρ₁', σ₂', g₁', Or.inr (EMove.mk hF₁ (RsThr.thr hl.flip (BsThr.mk hb hside')) hmZ
        ⟨z', hP'.fitsAt (hsp'.fitsAt_left hside' hF')⟩ hd), hP'.flip,
      JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _)
        (hb.ids.trans ((Finset.union_subset_union_left hids).trans Finset.subset_union_left)),
      ?_, ?_, hF₁, Or.inr ⟨hn, hmZ.ids.1, l', l, hl.flip, BsThr.mk hb hside', hmZ⟩⟩
    · rw [hmZ.ids.1]
      exact Finset.subset_union_left
    · rw [hmZ.ids.1]
      exact (Finset.union_subset_union (Finset.Subset.refl _) hmZ.ids.2).trans
        Finset.subset_union_left

omit [Nominal 𝔸 Y] in
theorem proof_rsplit_move_data {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hmE : E.move q B N l acc q') (hmv : Move sem σ (E.part q) l σ' (E.part q'))
    (hfit' : Fits sem σ' (E.part q')) (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ (σ₁' : Cfg 𝔸 S W Fml Z) (ρ₁' σ₂' : Cfg 𝔸 S W Fml Y) (g₁' : Part 𝔸 W Fml)
      (l₁ : MvLbl 𝔸 W Fml Z) (l₀ : MvLbl 𝔸 W Fml Y),
      (W3r M sem E d).joined.move (D, σ₁, (σ₂, g₁, q)) acc
        (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q')) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q') (D ∪ N ∪ supp z.1, ρ₁', (σ₂', g₁', q')) ∧
      FitsAt sem σ₁ g₁ z ∧ LRel NoRes l₁ l₀ ∧
      (l₀ = l ∨ (l₀ = .quiet ∧ ∃ s x r o', l = .cont s x r o')) ∧
      BsEnv sem E (σ₂, g₁, q) B N l₀ acc (σ₂', g₁', q') ∧ Move sem σ₁ g₁ l₁ σ₁' g₁' := by
  have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
  have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D ∪ N ∪ supp z.1 :=
    hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  rcases hmv.split_env hfit' hsp hside with
    ⟨ρ₁', g₁', hsp', hside', hmv₁, hnew⟩ | ⟨s, x, r, r', rfl, ho₂, hr, hj, hsp', hside'⟩
  · obtain ⟨l', σ₁', hmZ, hP', hl⟩ := hmv₁.rel hP.flip
    obtain ⟨z', hF'⟩ := hfit'
    exact ⟨σ₁', ρ₁', σ₂, g₁', l', l,
      EMove.mk hF₁ ⟨l, hl.flip, BsEnv.env hmE hnew hmv.ok hside'⟩ hmZ
        ⟨z', hP'.fitsAt (hsp'.fitsAt_left hside' hF')⟩ hd, hP'.flip,
      JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) hids', hF₁, hl.flip, Or.inl rfl,
      BsEnv.env hmE hnew hmv.ok hside', hmZ⟩
  · exact ⟨σ₁, ρ₁, (σ₂.dropOut s).dropTok s, g₁, .quiet, .quiet,
      EMove.mk hF₁ ⟨.quiet, .quiet, BsEnv.take hmE ho₂ hr hj hside'⟩ (Move.quiet rfl)
        ⟨z, hF₁⟩ hd, hP,
      JRel.mk hsp' hside' hfit' (Finset.Subset.refl _)
        ((Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans
          hids'), hF₁, .quiet, Or.inr ⟨rfl, s, x, r, _, rfl⟩, BsEnv.take hmE ho₂ hr hj hside',
      Move.quiet rfl⟩

end Data

section Colours

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {o : Option Fml} {D₀ : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {L : List (Rd 𝔸 S W Fml Y A E.Q)}

theorem Rounds.proof_of_tr (hW : NomSepAlg.W1 𝔸 W) (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (ht : (sys M sem E).tr u u')
    {L' : List (Rd 𝔸 S W Fml Y A E.Q)} (hL' : ∀ e ∈ L', RoundAt M sem E c F Mid Sp t e.1 u' e.2) :
    Rounds M sem E c F Mid Sp t o D₀ u' L' := by
  obtain ⟨_, -, h'⟩ := h.tr hW ht
  exact ⟨h'.base, h'.known, h'.sound, h'.tid, h'.tok, hL'⟩

theorem Rounds.proof_of_move (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {acc : Bool} (hm : (sys M sem E).move u acc u')
    {L' : List (Rd 𝔸 S W Fml Y A E.Q)} (hL' : ∀ e ∈ L', RoundAt M sem E c F Mid Sp t e.1 u' e.2) :
    Rounds M sem E c F Mid Sp t o D₀ u' L' := by
  have hK' := h.known.move hm
  have hG' := h.sound.move hm
  obtain ⟨hb, -, -, htD, htok, -⟩ := h
  cases hm with
  | @mk D σ σ' q q' B N l z hF hmE hmv hfit' hd =>
    exact ⟨hb.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', hG',
      Finset.mem_union_left _ (Finset.mem_union_left _ htD), fun h => by
        have h' : t ∈ σ.pool.dom := by
          rw [← hmv.ids.1]
          exact h
        rw [hmv.tok_of hF.out h']
        exact htok h', hL'⟩

theorem Colours.proof_no_ret (hR : Rounds M sem E c F Mid Sp t o D₀ u L) (hC : Colours t u L)
    {e : Rd 𝔸 S W Fml Y A E.Q} (he : e ∈ L.dropLast) (s : 𝔸) (r : Y ⊕ A) (p : Part 𝔸 W Fml) :
    e.2.2.1.pool.val s ≠ some (Tree.ret r, p) := by
  intro hs
  obtain rfl := (hR.rounds e (List.mem_of_mem_dropLast he)).valid.ret_id hs
  exact hC.last e he (FMap.mem_dom_of_eq_some hs)

theorem Colours.proof_mem_pool (hR : Rounds M sem E c F Mid Sp t o D₀ u L)
    {e : Rd 𝔸 S W Fml Y A E.Q} (he : e ∈ L) {s : 𝔸} (hs : s ∈ e.2.2.1.pool.dom) :
    s ∈ u.2.1.pool.dom := by
  have h := hR.rounds e he
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨st, D₁, σ₁, σ₂, g₁, q₁⟩ := e
  obtain ⟨ρ₁, hP, hJ, -⟩ := h.rel
  cases hJ with
  | mk hsp _ _ _ _ =>
    have hs' : s ∈ ρ₁.pool.dom := by
      rw [hP.pool.dom_eq]
      exact hs
    exact hsp.pool_sub_left hs'

theorem Colours.proof_step (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hR : Rounds M sem E c F Mid Sp t o D₀ (D, σ, q) L) (hC : Colours t (D, σ, q) L)
    (hF : FitsAt sem σ (E.part q) z) (hst : Step M sem σ (E.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp z.1))
    (hlast : ∀ e ∈ L.getLast?, ∀ r p, e.2.2.1.pool.val s ≠ some (Tree.ret r, p)) :
    ∃ L' : List (Rd 𝔸 S W Fml Y A E.Q),
      Rounds M sem E c F Mid Sp t o D₀ (D ∪ N ∪ supp z.1, σ', q) L' ∧
      Colours t (D ∪ N ∪ supp z.1, σ', q) L' ∧
      List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A E.Q => e'.1 = e.1 ∧
        (s ∈ e.2.2.1.pool.dom → ∃ σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', e.2.2.2) ∧ e.2.1 = D ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ Step M sem e.2.2.1 e.2.2.2.2.1 s B N σ₁') ∧
        (s ∉ e.2.2.1.pool.dom → ∃ (σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A))
            (x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (l : MvLbl 𝔸 W Fml (Y ⊕ A))
            (l₀ : MvLbl 𝔸 W Fml Y),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', x') ∧ e.2.1 = D ∧ σ₁'.pool = e.2.2.1.pool ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
          BsThr M sem E e.2.2.2 B N l₀ x' ∧ Move sem e.2.2.1 e.2.2.2.2.1 l σ₁' x'.2.1)) L L' := by
  have hstE : (sys M sem E).step (D, σ, q) (D ∪ N ∪ supp z.1, σ', q) := EStep.mk hF hst hd
  have hG' : Sound M sem E (D ∪ N ∪ supp z.1, σ', q) := hR.sound.step hstE
  have hBD : ∀ a ∈ B, a ∉ D := fun a ha haD =>
    Finset.disjoint_left.1 hd ha (Finset.mem_union_left _ haD)
  have htB : t ∉ B := fun h => hBD t h hR.tid
  have hz : supp z.1 ⊆ D := hR.known.supp_whole hF
  obtain ⟨L', hL'⟩ := proof_forall₂_of_mem (R := fun e e' : Rd 𝔸 S W Fml Y A E.Q =>
      RoundAt M sem E c F Mid Sp t e'.1 (D ∪ N ∪ supp z.1, σ', q) e'.2 ∧
      (e'.1 = e.1 ∧
        (s ∈ e.2.2.1.pool.dom → ∃ σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', e.2.2.2) ∧ e.2.1 = D ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ Step M sem e.2.2.1 e.2.2.2.2.1 s B N σ₁') ∧
        (s ∉ e.2.2.1.pool.dom → ∃ (σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A))
            (x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (l : MvLbl 𝔸 W Fml (Y ⊕ A))
            (l₀ : MvLbl 𝔸 W Fml Y),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', x') ∧ e.2.1 = D ∧ σ₁'.pool = e.2.2.1.pool ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
          BsThr M sem E e.2.2.2 B N l₀ x' ∧ Move sem e.2.2.1 e.2.2.2.2.1 l σ₁' x'.2.1)) ∧
      e'.2.2.1.pool.dom ⊆ e.2.2.1.pool.dom ∪ B ∧
      (s ∉ e.2.2.1.pool.dom → e'.2.2.1.pool = e.2.2.1.pool) ∧
      (∀ a ∈ σ'.pool.dom, a ∈ e.2.2.1.pool.dom → a ∈ e'.2.2.1.pool.dom) ∧
      (∀ a ∈ B, a ∈ σ'.pool.dom → s ∈ e.2.2.1.pool.dom → a ∈ e'.2.2.1.pool.dom) ∧
      e.2.2.1.pool.dom ⊆ D) L fun e he => by
    have hret : ∀ r p, e.2.2.1.pool.val s ≠ some (Tree.ret r, p) := by
      rcases proof_mem_dropLast_or he with h | h
      · exact Colours.proof_no_ret hR hC h s
      · exact hlast e h
    have h := hR.rounds e he
    obtain ⟨st, D₁, σ₁, σ₂, g₁, q₁⟩ := e
    obtain ⟨ρ₁, hP, hJ, hDD, hsubD, -, hpids⟩ := h.rel
    cases hJ with
    | mk hsp hside _ _ hids =>
      obtain rfl : D₁ = D := Finset.Subset.antisymm
        ((hsubD z hF).trans (Finset.union_subset (Finset.Subset.refl _) hz)) hDD
      obtain ⟨σ₁', ρ₁', σ₂', g₁', hv, hP', hJ', hi1, hiN, hF₁, hcase⟩ :=
        proof_rsplit_step_data (d := Tree.go c) hW hP hsp hside hids hF hst hd hret
          fun c₀ p₀ h₀ =>
            ⟨fun k v κ e => not_thrFault_step (e ▸ (hR.sound.thread (hsp.pool.right h₀)).1),
              (hR.sound.thread (hsp.pool.right h₀)).2⟩
      have hsp' : Split σ' ρ₁' σ₂' := by
        cases hJ' with
        | mk h _ _ _ _ => exact h
      have hr : (sys M sem (E.resume M sem (Tree.go c) F)).Reach (D₁, σ₁, (σ₂, g₁, q))
          (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) :=
        reach_resume_iff.2 (Relation.ReflTransGen.single (Or.inl hv))
      refine ⟨(st, (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q))),
        ⟨h.start, h.sup, h.fits, h.reach.trans hr, h.valid.reach hr, ρ₁', hP', hJ',
          Finset.Subset.refl _, fun _ _ => Finset.subset_union_left, hG',
          hiN.trans ((Finset.union_subset_union_left hpids).trans Finset.subset_union_left)⟩,
        ⟨rfl, fun hs₁ => ?_, fun hs₁ => ?_⟩, hi1, fun hs₁ => ?_, fun a ha ha₁ => ?_,
        fun a haB ha hs₁ => ?_, fun a ha => hpids (Finset.mem_union_left _ ha)⟩
      · rcases hcase with ⟨-, rfl, rfl, hstep⟩ | ⟨hn, -⟩
        · exact ⟨σ₁', rfl, rfl, hF₁, hstep⟩
        · exact (hn hs₁).elim
      · rcases hcase with ⟨hn, -⟩ | ⟨-, hpool, l, l₀, hl, hb, hm⟩
        · exact (hs₁ hn).elim
        · exact ⟨σ₁', (σ₂', g₁', q), l, l₀, rfl, rfl, hpool, hF₁, hl, hb, hm⟩
      · rcases hcase with ⟨hn, -⟩ | ⟨-, hpool, -⟩
        · exact (hs₁ hn).elim
        · exact hpool
      · rcases hcase with ⟨-, rfl, -, -⟩ | ⟨-, hpool, -⟩
        · rcases hsp'.pool.mem_dom.1 ha with h' | h'
          · show a ∈ σ₁'.pool.dom
            rw [← hP'.pool.dom_eq]
            exact h'
          · have ha₂ : a ∈ ρ₁.pool.dom := by
              rw [hP.pool.dom_eq]
              exact ha₁
            exact (Finset.disjoint_left.1 hsp.pool.disjoint ha₂ h').elim
        · show a ∈ σ₁'.pool.dom
          rw [hpool]
          exact ha₁
      · rcases hcase with ⟨-, rfl, -, -⟩ | ⟨hn, -⟩
        · rcases hsp'.pool.mem_dom.1 ha with h' | h'
          · show a ∈ σ₁'.pool.dom
            rw [← hP'.pool.dom_eq]
            exact h'
          · exact (hBD a haB (hids (Finset.mem_union_left _ h'))).elim
        · exact (hn hs₁).elim
  refine ⟨L', Rounds.proof_of_tr hW hR (Or.inl hstE) fun e' he' => ?_, ⟨?_, ?_, ?_⟩,
    hL'.imp fun _ _ h => h.2.1⟩
  · obtain ⟨e, -, h⟩ := proof_forall₂_exists_right hL' he'
    exact h.1
  · intro e' he' ht
    obtain ⟨e, he, h⟩ := proof_forall₂_exists_right (proof_forall₂_dropLast hL') he'
    rcases Finset.mem_union.1 (h.2.2.1 ht) with h' | h'
    · exact hC.last e he h'
    · exact htB h'
  · refine proof_forall₂_pairwise hL' hC.apart fun a b a' b' _ _ hRa hRb hab => ?_
    refine Finset.disjoint_left.2 fun x hxa hxb => ?_
    by_cases hsb : s ∈ b.2.2.1.pool.dom
    · have hsa : s ∉ a.2.2.1.pool.dom := fun hsa => Finset.disjoint_left.1 hab hsa hsb
      rw [hRa.2.2.2.1 hsa] at hxa
      rcases Finset.mem_union.1 (hRb.2.2.1 hxb) with h' | h'
      · exact Finset.disjoint_left.1 hab hxa h'
      · exact hBD x h' (hRa.2.2.2.2.2.2 hxa)
    · rw [hRb.2.2.2.1 hsb] at hxb
      rcases Finset.mem_union.1 (hRa.2.2.1 hxa) with h' | h'
      · exact Finset.disjoint_left.1 hab h' hxb
      · exact hBD x h' (hRb.2.2.2.2.2.2 hxb)
  · intro a ha
    change a ∈ σ'.pool.dom at ha
    rcases Finset.mem_union.1 (hst.pool_dom ha) with haσ | haB
    · rcases hC.cover a haσ with ⟨e, he, hae⟩ | ⟨hat, y, p, hy⟩
      · obtain ⟨e', he', h⟩ := proof_forall₂_exists_left hL' he
        exact Or.inl ⟨e', he', h.2.2.2.2.1 a ha hae⟩
      · by_cases has : a = s
        · have hs' : σ.pool.val s = some (Tree.ret y, p) := by
            rw [← has, hat]
            exact hy
          obtain ⟨-, rfl⟩ := Step.proof_eq_ret hst hs'
          simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, Finset.mem_erase] at ha
          exact (ha.1 has).elim
        · exact Or.inr ⟨hat, y, p,
            (Step.proof_pool_val_of_ne hst (fun h => has (hat.trans h)) htB).trans hy⟩
    · rcases hC.cover s hst.mem_pool with ⟨e, he, hse⟩ | ⟨hst', y, p, hy⟩
      · obtain ⟨e', he', h⟩ := proof_forall₂_exists_left hL' he
        exact Or.inl ⟨e', he', h.2.2.2.2.2.1 a haB ha hse⟩
      · have hs' : σ.pool.val s = some (Tree.ret y, p) := by
          rw [hst']
          exact hy
        obtain ⟨rfl, -⟩ := Step.proof_eq_ret hst hs'
        exact (Finset.notMem_empty a haB).elim

theorem Colours.proof_move {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q q' : E.Q}
    {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hR : Rounds M sem E c F Mid Sp t o D₀ (D, σ, q) L) (hC : Colours t (D, σ, q) L)
    (hF : FitsAt sem σ (E.part q) z) (hmE : E.move q B N l acc q')
    (hmv : Move sem σ (E.part q) l σ' (E.part q')) (hfit' : Fits sem σ' (E.part q'))
    (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ L' : List (Rd 𝔸 S W Fml Y A E.Q),
      Rounds M sem E c F Mid Sp t o D₀ (D ∪ N ∪ supp z.1, σ', q') L' ∧
      Colours t (D ∪ N ∪ supp z.1, σ', q') L' ∧
      List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A E.Q => e'.1 = e.1 ∧
        ∃ (σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)) (x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
            (l₁ : MvLbl 𝔸 W Fml (Y ⊕ A)) (l₀ : MvLbl 𝔸 W Fml Y),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', x') ∧ e.2.1 = D ∧ σ₁'.pool = e.2.2.1.pool ∧
          x'.2.2 = q' ∧ FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l₁ l₀ ∧
          (l₀ = l ∨ (l₀ = .quiet ∧ ∃ s x r o', l = .cont s x r o')) ∧
          BsEnv sem E e.2.2.2 B N l₀ acc x' ∧ Move sem e.2.2.1 e.2.2.2.2.1 l₁ σ₁' x'.2.1) L L' := by
  have hmE' : (sys M sem E).move (D, σ, q) acc (D ∪ N ∪ supp z.1, σ', q') :=
    EMove.mk hF hmE hmv hfit' hd
  have hG' : Sound M sem E (D ∪ N ∪ supp z.1, σ', q') := hR.sound.move hmE'
  have hz : supp z.1 ⊆ D := hR.known.supp_whole hF
  have hD' : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨L', hL'⟩ := proof_forall₂_of_mem (R := fun e e' : Rd 𝔸 S W Fml Y A E.Q =>
      RoundAt M sem E c F Mid Sp t e'.1 (D ∪ N ∪ supp z.1, σ', q') e'.2 ∧
      (e'.1 = e.1 ∧
        ∃ (σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)) (x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
            (l₁ : MvLbl 𝔸 W Fml (Y ⊕ A)) (l₀ : MvLbl 𝔸 W Fml Y),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', x') ∧ e.2.1 = D ∧ σ₁'.pool = e.2.2.1.pool ∧
          x'.2.2 = q' ∧ FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l₁ l₀ ∧
          (l₀ = l ∨ (l₀ = .quiet ∧ ∃ s x r o', l = .cont s x r o')) ∧
          BsEnv sem E e.2.2.2 B N l₀ acc x' ∧ Move sem e.2.2.1 e.2.2.2.2.1 l₁ σ₁' x'.2.1) ∧
      e'.2.2.1.pool = e.2.2.1.pool) L fun e he => by
    have h := hR.rounds e he
    obtain ⟨st, D₁, σ₁, σ₂, g₁, q₁⟩ := e
    obtain ⟨ρ₁, hP, hJ, hDD, hsubD, -, hpids⟩ := h.rel
    cases hJ with
    | mk hsp hside _ _ hids =>
      obtain rfl : D₁ = D := Finset.Subset.antisymm
        ((hsubD z hF).trans (Finset.union_subset (Finset.Subset.refl _) hz)) hDD
      obtain ⟨σ₁', ρ₁', σ₂', g₁', l₁, l₀, hv, hP', hJ', hF₁, hl, hl₀, hb, hm⟩ :=
        proof_rsplit_move_data (M := M) (d := Tree.go c) hP hsp hside hids hF hmE hmv hfit' hd
      have hr : (sys M sem (E.resume M sem (Tree.go c) F)).Reach (D₁, σ₁, (σ₂, g₁, q))
          (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q')) :=
        reach_resume_iff.2 (Relation.ReflTransGen.single (Or.inr ⟨acc, hv⟩))
      refine ⟨(st, (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q'))),
        ⟨h.start, h.sup, h.fits, h.reach.trans hr, h.valid.reach hr, ρ₁', hP', hJ',
          Finset.Subset.refl _, fun _ _ => Finset.subset_union_left, hG', ?_⟩,
        ⟨rfl, σ₁', (σ₂', g₁', q'), l₁, l₀, rfl, rfl, hm.ids.1, rfl, hF₁, hl, hl₀, hb, hm⟩,
        hm.ids.1⟩
      show σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ D₁ ∪ N ∪ supp z.1
      rw [hm.ids.1]
      exact (Finset.union_subset_union (Finset.Subset.refl _) hm.ids.2).trans (hpids.trans hD')
  have hpool : σ'.pool = σ.pool := hmv.ids.1
  refine ⟨L', Rounds.proof_of_move hR hmE' fun e' he' => ?_, ⟨?_, ?_, ?_⟩,
    hL'.imp fun _ _ h => h.2.1⟩
  · obtain ⟨e, -, h⟩ := proof_forall₂_exists_right hL' he'
    exact h.1
  · intro e' he'
    obtain ⟨e, he, h⟩ := proof_forall₂_exists_right (proof_forall₂_dropLast hL') he'
    rw [h.2.2]
    exact hC.last e he
  · refine proof_forall₂_pairwise hL' hC.apart fun a b a' b' _ _ hRa hRb hab => ?_
    rw [hRa.2.2, hRb.2.2]
    exact hab
  · intro a ha
    change a ∈ σ'.pool.dom at ha
    rw [hpool] at ha
    rcases hC.cover a ha with ⟨e, he, hae⟩ | ⟨hat, y, p, hy⟩
    · obtain ⟨e', he', h⟩ := proof_forall₂_exists_left hL' he
      exact Or.inl ⟨e', he', by rw [h.2.2]; exact hae⟩
    · refine Or.inr ⟨hat, y, p, ?_⟩
      change σ'.pool.val t = _
      rw [hpool]
      exact hy

theorem RoundAt.proof_ret_cont {st : RStart 𝔸 S W Fml Y A E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (hK : Known E u.1 u.2.1 u.2.2) (htD : t ∈ u.1) (h : RoundAt M sem E c F Mid Sp t st u v)
    {r : Y ⊕ A} {p' : Part 𝔸 W Fml} (hs : v.2.1.pool.val t = some (Tree.ret r, p')) :
    ∃ g₁' : Part 𝔸 W Fml,
      (W3r M sem E (Tree.go c)).a v (v.1, (v.2.1.dropThr t).putOut t r p', v.2.2) ∧
      (W3r M sem E (Tree.go c)).b (v.1, (v.2.1.dropThr t).putOut t r p', v.2.2)
        (v.1, (v.2.1.dropThr t).dropTok t,
          ((v.2.2.1.setThr t (Tree.go c r) p').putTok t (v.2.1.tok.val t), g₁', v.2.2.2.2)) ∧
      RoundAt M sem E c F Mid Sp t st u (v.1, (v.2.1.dropThr t).dropTok t,
          ((v.2.2.1.setThr t (Tree.go c r) p').putTok t (v.2.1.tok.val t), g₁', v.2.2.2.2)) ∧
      u.2.1.pool.val t = some (Tree.go c r, p') := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ := h.rel
  cases hJ with
  | mk hsp hside hfit _ hids =>
    obtain ⟨z, hF⟩ := hfit
    have hz : supp z.1 ⊆ D := hK.supp_whole hF
    obtain rfl : D₁ = D := Finset.Subset.antisymm
      ((hsubD z hF).trans (Finset.union_subset (Finset.Subset.refl _) hz)) hDD
    obtain ⟨c', hρ, hcb⟩ := hP.thr hs
    obtain rfl : c' = Tree.go c r := by
      rw [show c' = Tree.bind (Tree.ret r) (Tree.go c) from hcb, Tree.ret_bind]
    obtain ⟨g₁', ha, hb, hP', hsp', hside'⟩ := resume_norm (M := M) D₁ hP hsp hside hF hs
    have e₀ : D₁ ∪ ∅ ∪ supp z.1 = D₁ := by
      rw [Finset.union_empty, Finset.union_eq_left.2 hz]
    rw [e₀] at ha
    rw [e₀, e₀] at hb
    have hr : (sys M sem (E.resume M sem (Tree.go c) F)).Reach (D₁, σ₁, (σ₂, g₁, q))
        (D₁, (σ₁.dropThr t).dropTok t,
          ((σ₂.setThr t (Tree.go c r) p').putTok t (σ₁.tok.val t), g₁', q)) :=
      reach_resume_iff.2 (Relation.ReflTransGen.head (Or.inl (Or.inl ha))
        (Relation.ReflTransGen.single (Or.inl (Or.inr hb))))
    have hids' : ((σ₂.setThr t (Tree.go c r) p').putTok t (σ₁.tok.val t)).pool.dom ∪
        ((σ₂.setThr t (Tree.go c r) p').putTok t (σ₁.tok.val t)).out.dom ⊆ D₁ := by
      intro a ha'
      simp only [Cfg.setThr, Cfg.putTok, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert] at ha'
      rcases ha' with (rfl | ha') | ha'
      · exact htD
      · exact hids (Finset.mem_union_left _ ha')
      · exact hids (Finset.mem_union_right _ ha')
    have hpids' : ((σ₁.dropThr t).dropTok t).pool.dom ∪ ((σ₁.dropThr t).dropTok t).out.dom ⊆ D₁ :=
      (Finset.union_subset_union (Finset.erase_subset _ _) (Finset.Subset.refl _)).trans hpids
    exact ⟨g₁', ha, hb, ⟨h.start, h.sup, h.fits, h.reach.trans hr, h.valid.reach hr, _, hP',
      JRel.mk hsp' hside' ⟨z, hF⟩ (Finset.Subset.refl _) hids', Finset.Subset.refl _,
      fun _ _ => Finset.subset_union_left, hG, hpids'⟩, hsp.pool.left hρ⟩

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hc : FunSupports (↑D₀ : Set 𝔸) c)
  (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) → ∀ q, F q → F (π • q))
  (hSp : StopOk sem Sp o)
  (hk : ∀ D x p, D₀ ⊆ D → Supports (↑D : Set 𝔸) x → (Sum.inr x, p) ∈ Mid D →
    ValidRuns M sem Mid Sp D (c x) p)

include hW hM hE hI hsem hc hFπ hSp hk

theorem Colours.proof_snoc {e : Rd 𝔸 S W Fml Y A E.Q}
    (hR : Rounds M sem E c F Mid Sp t o D₀ u (L ++ [e])) (hC : Colours t u (L ++ [e]))
    {x' : A} {p' : Part 𝔸 W Fml}
    (hs : e.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), p')) :
    ∃ (g₁' g₂ : Part 𝔸 W Fml),
      let v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) :=
        (e.2.1, (e.2.2.1.dropThr t).putOut t (Sum.inr x') p', e.2.2.2)
      let v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) :=
        (e.2.1, (e.2.2.1.dropThr t).dropTok t,
          ((e.2.2.2.1.setThr t (Tree.go c (Sum.inr x')) p').putTok t (e.2.2.1.tok.val t), g₁',
            e.2.2.2.2.2))
      let e' : Rd 𝔸 S W Fml Y A E.Q :=
        (⟨u.1, u.2.1.toTbl, x', p', u.2.1.tok.val t, (u.2.1.sansD16 t, g₂, u.2.2)⟩,
          (u.1, Cfg.one u.2.1.toTbl t (c x') p' (u.2.1.tok.val t), (u.2.1.sansD16 t, g₂, u.2.2)))
      (W3r M sem E (Tree.go c)).a e.2 v₁ ∧ (W3r M sem E (Tree.go c)).b v₁ v' ∧
      Rounds M sem E c F Mid Sp t o D₀ u (L ++ [(e.1, v'), e']) ∧
      Colours t u (L ++ [(e.1, v'), e']) := by
  have he : e ∈ L ++ [e] := List.mem_append_right _ (List.mem_singleton_self _)
  have h := hR.rounds e he
  obtain ⟨hthr, -, hmid, hsup⟩ := h.ret hR.known hs
  obtain ⟨g₁', ha, hb, hRd, -⟩ := h.proof_ret_cont hR.known hR.tid hs
  obtain ⟨D, σ, q⟩ := u
  have htok : σ.tok.val t = o := hR.tok (FMap.mem_dom_of_eq_some hthr)
  obtain ⟨g₂, hR₂⟩ := RoundAt.init (F := F) hW hM hE hI hsem hc hFπ hR.base hR.known hR.sound hthr
    (hk D x' p' hR.base hsup hmid) (by rw [htok]; exact hSp)
  have e2 : ∀ x y : Rd 𝔸 S W Fml Y A E.Q, L ++ [x, y] = (L ++ [x]) ++ [y] := fun x y => by simp
  refine ⟨g₁', g₂, ha, hb, ⟨hR.base, hR.known, hR.sound, hR.tid, hR.tok, fun e'' he'' => ?_⟩,
    ⟨?_, ?_, ?_⟩⟩
  · rcases List.mem_append.1 he'' with h' | h'
    · exact hR.rounds e'' (List.mem_append_left _ h')
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact hRd
      · obtain rfl := List.mem_singleton.1 h'
        exact hR₂
  · intro e'' he''
    rw [e2, List.dropLast_concat] at he''
    rcases List.mem_append.1 he'' with h' | h'
    · exact hC.last e'' (by rw [List.dropLast_concat]; exact h')
    · obtain rfl := List.mem_singleton.1 h'
      show t ∉ (e.2.2.1.pool.erase t).dom
      rw [FMap.dom_erase]
      exact Finset.notMem_erase t _
  · obtain ⟨h1, -, h3⟩ := List.pairwise_append.1 hC.apart
    refine List.pairwise_append.2 ⟨h1, List.pairwise_pair.2 ?_, fun x hx y hy => ?_⟩
    · show Disjoint (e.2.2.1.pool.erase t).dom (FMap.single t (c x', p')).dom
      rw [FMap.dom_erase, FMap.dom_single]
      exact Finset.disjoint_singleton_right.2 (Finset.notMem_erase t _)
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact Finset.disjoint_of_subset_right (Finset.erase_subset t _)
          (h3 x hx e (List.mem_singleton_self _))
      · obtain rfl := List.mem_singleton.1 hy
        show Disjoint x.2.2.1.pool.dom (FMap.single t (c x', p')).dom
        rw [FMap.dom_single]
        exact Finset.disjoint_singleton_right.2 (hC.last x (by rw [List.dropLast_concat]; exact hx))
  · intro s' hs'
    rcases hC.cover s' hs' with ⟨e'', he'', hse⟩ | h'
    · rcases List.mem_append.1 he'' with h' | h'
      · exact Or.inl ⟨e'', List.mem_append_left _ h', hse⟩
      · obtain rfl := (List.mem_singleton.1 h').symm
        by_cases hst : s' = t
        · refine Or.inl ⟨_, List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_singleton_self _)), ?_⟩
          show s' ∈ (FMap.single t (c x', p')).dom
          rw [FMap.dom_single, hst]
          exact Finset.mem_singleton_self t
        · refine Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩
          show s' ∈ (e.2.2.1.pool.erase t).dom
          rw [FMap.dom_erase]
          exact Finset.mem_erase.2 ⟨hst, hse⟩
    · exact Or.inr h'

omit hW hM hE hI hsem hc hFπ hSp hk in
theorem Colours.proof_fin {e : Rd 𝔸 S W Fml Y A E.Q}
    (hR : Rounds M sem E c F Mid Sp t o D₀ u (L ++ [e])) (hC : Colours t u (L ++ [e]))
    {y : Y} {p' : Part 𝔸 W Fml}
    (hs : e.2.2.1.pool.val t = some (Tree.ret (Sum.inl y), p')) :
    ∃ g₁' : Part 𝔸 W Fml,
      let v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) :=
        (e.2.1, (e.2.2.1.dropThr t).putOut t (Sum.inl y) p', e.2.2.2)
      let v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) :=
        (e.2.1, (e.2.2.1.dropThr t).dropTok t,
          ((e.2.2.2.1.setThr t (Tree.go c (Sum.inl y)) p').putTok t (e.2.2.1.tok.val t), g₁',
            e.2.2.2.2.2))
      (W3r M sem E (Tree.go c)).a e.2 v₁ ∧ (W3r M sem E (Tree.go c)).b v₁ v' ∧
      u.2.1.pool.val t = some (Tree.ret y, p') ∧
      Rounds M sem E c F Mid Sp t o D₀ u (L ++ [(e.1, v')]) ∧
      Colours t u (L ++ [(e.1, v')]) := by
  have he : e ∈ L ++ [e] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨g₁', ha, hb, hRd, hσt⟩ := (hR.rounds e he).proof_ret_cont hR.known hR.tid hs
  refine ⟨g₁', ha, hb, hσt, ⟨hR.base, hR.known, hR.sound, hR.tid, hR.tok, fun e'' he'' => ?_⟩,
    ⟨?_, ?_, ?_⟩⟩
  · rcases List.mem_append.1 he'' with h' | h'
    · exact hR.rounds e'' (List.mem_append_left _ h')
    · obtain rfl := List.mem_singleton.1 h'
      exact hRd
  · intro e'' he''
    rw [List.dropLast_concat] at he''
    exact hC.last e'' (by rw [List.dropLast_concat]; exact he'')
  · obtain ⟨h1, -, h3⟩ := List.pairwise_append.1 hC.apart
    refine List.pairwise_append.2 ⟨h1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    exact Finset.disjoint_of_subset_right (Finset.erase_subset t _)
      (h3 x hx e (List.mem_singleton_self _))
  · intro s' hs'
    rcases hC.cover s' hs' with ⟨e'', he'', hse⟩ | h'
    · rcases List.mem_append.1 he'' with h' | h'
      · exact Or.inl ⟨e'', List.mem_append_left _ h', hse⟩
      · obtain rfl := (List.mem_singleton.1 h').symm
        by_cases hst : s' = t
        · exact Or.inr ⟨hst, y, p', hσt⟩
        · refine Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          show s' ∈ (e.2.2.1.pool.erase t).dom
          rw [FMap.dom_erase]
          exact Finset.mem_erase.2 ⟨hst, hse⟩
    · exact Or.inr h'

omit hk in
theorem Colours.proof_init {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}
    (hD : D₀ ⊆ D) (hSt : Start E D T t p o q)
    (hG : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hv : ValidRuns M sem Mid Sp D (c a) p) :
    ∃ e : Rd 𝔸 S W Fml Y A E.Q,
      Rounds M sem E c F Mid Sp t o D₀ (D, Cfg.one T t (Tree.dagger c a) p o, q) [e] ∧
      Colours t (D, Cfg.one T t (Tree.dagger c a) p o, q) [e] ∧
      e.1.x = a ∧ e.1.p = p ∧ e.1.D = D ∧ e.2.1 = D ∧
      e.2.2.1 = Cfg.one T t (c a) p o ∧ e.2.2.2 = e.1.rest := by
  have hthr : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).pool.val t =
      some (Tree.dagger c a, p) := FMap.val_single_self _ _
  have htok : (Cfg.one T t (Tree.dagger c a) p o : Cfg 𝔸 S W Fml Y).tok.val t = o :=
    tokOne_val_self t o
  have hK : Known E D (Cfg.one T t (Tree.dagger c a) p o) q :=
    hSt.known (hG.here.sup t _ p hthr)
  obtain ⟨g₁, hR⟩ := RoundAt.init (F := F) hW hM hE hI hsem hc hFπ hD hK hG hthr hv
    (by rw [htok]; exact hSp)
  rw [htok] at hR
  refine ⟨(⟨D, T, a, p, o, ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q)⟩,
      (D, Cfg.one T t (c a) p o, ((Cfg.one T t (Tree.dagger c a) p o).sansD16 t, g₁, q))),
    ⟨hD, hK, hG, hSt.id, fun _ => htok, fun e' he' => ?_⟩,
    ⟨fun e' he' => (List.not_mem_nil he').elim, List.pairwise_singleton _ _,
      fun s hs => Or.inl ⟨_, List.mem_singleton_self _, hs⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain rfl := List.mem_singleton.1 he'
  exact hR

end Colours

end SSA.SC.Pool

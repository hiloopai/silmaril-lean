module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackInvEnv.lean
   Revision 292a06459da26711d8b4d83684745d756f962404. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V292a0645.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp tk_eq_of_snd tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private def ohd : Option (LCell Fml) → Bool
  | none => false
  | some c => c.held

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem ojoin_hd {a b c : Option (LCell Fml)} (h : OJoin a b c) :
    ohd c = (ohd a || ohd b) ∧ ¬ (ohd a = true ∧ ohd b = true) := by
  cases a with
  | none =>
    rw [OJoin.none_left_iff] at h
    subst h
    simp [ohd]
  | some a =>
    cases b with
    | none =>
      rw [OJoin.none_right_iff] at h
      subst h
      simp [ohd]
    | some b =>
      cases c with
      | none => exact absurd h (OJoin.not_some_some_none)
      | some c =>
        obtain ⟨-, -, -, h4, h5⟩ := LCell.cjoin_iff.1 (OJoin.some_iff.1 h)
        exact ⟨h5, h4⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem ojoin_ne_none {a b c : Option (LCell Fml)} (h : OJoin a b c) (ha : a ≠ none) : c ≠ none :=
  fun hc => ha ((OJoin.eq_none_iff h).1 hc).1

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem ojoin_ne_none_right {a b c : Option (LCell Fml)} (h : OJoin a b c) (hb : b ≠ none) :
    c ≠ none :=
  fun hc => hb ((OJoin.eq_none_iff h).1 hc).2

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem ojoin_ne_none_r {β : Type*} [Cell β] {a b c : Option β} (h : OJoin a b c) (hb : b ≠ none) :
    c ≠ none :=
  fun hc => hb ((OJoin.eq_none_iff h).1 hc).2

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem ojoin_excl {β : Type u} {a b : β} {c : Option (Excl β)} :
    ¬ OJoin (some (Excl.mk a)) (some (Excl.mk b)) c := by
  cases c with
  | none => exact OJoin.not_some_some_none
  | some c => exact fun h => Excl.not_cjoin (OJoin.some_iff.1 h)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem tkn_eq_tk (p : Part 𝔸 W Fml) : tkn p = tk p := rfl

private theorem tkn_join {a b c : Part 𝔸 W Fml} (h : Join a b c) : tkn c = tkn a ∪ tkn b := tk_join h

private theorem tkn_left {a b c : Part 𝔸 W Fml} (h : Join a b c) : tkn a ⊆ tkn c := tk_subset_left h

private theorem tkn_right {a b c : Part 𝔸 W Fml} (h : Join a b c) : tkn b ⊆ tkn c := tk_subset_right h

private theorem supp_tok_join {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c.2 = supp a.2 ∪ supp b.2 :=
  (prodAlg_W1 FMap.w1 (prodAlg_W1 FMap.w1 FMap.w1) : NomSepAlg.W1 𝔸 (Tok 𝔸 Fml)) _ _ _ h.2

private theorem supp_tok_left {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) a.2 ⊆ supp c.2 := by
  rw [supp_tok_join h]; exact Finset.subset_union_left

private theorem supp_tok_right {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) b.2 ⊆ supp c.2 := by
  rw [supp_tok_join h]; exact Finset.subset_union_right

omit [NomSepAlg 𝔸 W] in
private theorem tkn_sub_supp2 (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p.2 := tk_subset_supp p

private theorem supp2_sub_supp (p : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) p.2 ⊆ supp p := by
  rw [show supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 from supp_prod p.1 p.2]
  exact Finset.subset_union_right

private theorem tkn_sub_supp (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p :=
  (tkn_sub_supp2 p).trans (supp2_sub_supp p)

private theorem supp_hdl_sub (a : 𝔸) (Q : Fml) : supp (𝔸 := 𝔸) (hdl W a Q) ⊆ {a} ∪ supp Q :=
  supp_subset fun π hπ => by
    rw [smul_hdl, hπ a (by simp), smul_eq_of_fixes_supp fun b hb => hπ b (by simp [hb])]

private theorem supp_runTok_sub (a : 𝔸) (Q : Fml) : supp (𝔸 := 𝔸) (runTok W a Q) ⊆ {a} ∪ supp Q :=
  supp_subset fun π hπ => by
    rw [smul_runTok, hπ a (by simp), smul_eq_of_fixes_supp fun b hb => hπ b (by simp [hb])]

private theorem supp_cell_full_sub (ℓ : 𝔸) (b : Bool) (R : Fml) :
    supp (𝔸 := 𝔸) (cell W ℓ (LCell.full b R)) ⊆ {ℓ} ∪ supp R :=
  supp_subset fun π hπ => by
    rw [smul_cell, hπ ℓ (by simp)]
    congr 1
    exact LCell.ext rfl rfl (smul_eq_of_fixes_supp fun c hc =>
      hπ c (by simp only [LCell.full_fml] at hc; simp [hc]))

private theorem supp_cell_setHeld (ℓ : 𝔸) (c : LCell Fml) (b : Bool) :
    supp (𝔸 := 𝔸) (cell W ℓ (c.setHeld b)).2 ⊆ supp (cell W ℓ c).2 :=
  supp_subset fun π hπ => by
    have h := smul_eq_of_fixes_supp (x := (cell W ℓ c).2) fun a ha => hπ a ha
    have h' : (π • cell W ℓ c).2 = (cell W ℓ c).2 := h
    rw [smul_cell] at h'
    have h1 := congrArg (fun t : Tok 𝔸 Fml => t.2.1.val ℓ) h'
    simp only [cell, FMap.val_single_self] at h1
    by_cases hℓ : π ℓ = ℓ
    · rw [hℓ, FMap.val_single_self] at h1
      have hc : π • c = c := Option.some.inj h1
      show (π • cell W ℓ (c.setHeld b)).2 = _
      rw [smul_cell, hℓ]
      congr 2
      have := congrArg LCell.fml hc
      exact LCell.ext rfl rfl this
    · rw [FMap.val_single_of_ne (Ne.symm hℓ)] at h1
      exact absurd h1 (by simp)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem bj_env_split {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml}
    (h : BigJoin (σ.part g) σ.slots z) (h' : BigJoin (σ.part g') σ.slots z') :
    ∃ R, Join g R z ∧ Join g' R z' := by
  obtain ⟨R, hR, hj⟩ := h.take Cfg.env_mem_slots
  obtain ⟨R', hR', hj'⟩ := h'.take Cfg.env_mem_slots
  have e : R' = R := by
    refine (hR'.congr fun i hi => ?_).func hR
    have hi' : i ≠ Slot.env := Finset.ne_of_mem_erase hi
    cases i <;> first | rfl | exact absurd rfl hi'
  subst e
  exact ⟨R', hj, hj'⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem bj_pair {ι L : Type*} [DecidableEq ι] [SepAlg L] {f : ι → L} {s : Finset ι} {x : L}
    {i j : ι} (h : BigJoin f s x) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ∃ c r, Join (f i) (f j) c ∧ Join c r x := by
  obtain ⟨r, hr, h1⟩ := h.take hi
  obtain ⟨r', -, h2⟩ := hr.take (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩)
  obtain ⟨fh, h3, h4⟩ := join_assoc (join_comm h2) (join_comm h1)
  exact ⟨fh, r', join_comm h3, join_comm h4⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private def Lbl.IsLk : SSA.Pool.Lbl 𝔸 W Fml → Prop
  | .newlock _ _ _ => True
  | .acquire _ _ => True
  | .release _ _ => True
  | .destroy _ _ => True
  | _ => False

private def Lbl.takes : SSA.Pool.Lbl 𝔸 W Fml → Part 𝔸 W Fml
  | .join _ p => p
  | .acquire _ r => r
  | .destroy _ r => r
  | _ => emp

private def Lbl.gives : SSA.Pool.Lbl 𝔸 W Fml → Part 𝔸 W Fml
  | .stop _ p => p
  | .release _ r => r
  | .newlock _ _ r => r
  | _ => emp

private def TblStep : SSA.Pool.Lbl 𝔸 W Fml → Tbl 𝔸 W Fml → Tbl 𝔸 W Fml → Part 𝔸 W Fml → Prop
  | .fork a Q, T, T', _ => T.th.val a = none ∧ T' = T.thIns a (Q, .running)
  | .stop a pq, T, T', g => (∃ Q, T.th.val a = some (Q, .running) ∧
      T' = T.thIns a (Q, .stopped pq) ∧ Sub pq g) ∨ (T.th.val a = none ∧ T' = T)
  | .join a pq, T, T', _ => ∃ Q, T.th.val a = some (Q, .stopped pq) ∧ T' = T.thDel a
  | .detach a, T, T', _ => ∃ Q e, T.th.val a = some (Q, e) ∧ e.part = emp ∧ T' = T.thDel a
  | .newlock ℓ R r, T, T', g => T.lk.val ℓ = none ∧ T' = T.lkIns ℓ (R, .free r) ∧ Sub r g ∧ r ∈ sem R
  | .acquire ℓ r, T, T', _ => ∃ R, T.lk.val ℓ = some (R, .free r) ∧ T' = T.lkIns ℓ (R, .held)
  | .release ℓ r, T, T', g => ∃ R, T.lk.val ℓ = some (R, .held) ∧ T' = T.lkIns ℓ (R, .free r) ∧
      Sub r g
  | .destroy ℓ r, T, T', _ => ∃ R, T.lk.val ℓ = some (R, .free r) ∧ T' = T.lkDel ℓ

private def EntTok : SSA.Pool.Lbl 𝔸 W Fml → Part 𝔸 W Fml → Prop
  | .stop a _, g => ∃ g₁ Q, Join g₁ (runTok W a Q) g
  | .join a _, g => ∃ p₀ Q, Join p₀ (hdl W a Q) g
  | .detach a, g => ∃ p₀ Q, Join p₀ (hdl W a Q) g
  | .acquire ℓ _, g => ∃ p₀ cl, Join p₀ (cell W ℓ cl) g
  | .destroy ℓ _, g => ∃ p₀ cl, Join p₀ (cell W ℓ cl) g
  | .release ℓ _, g => ∃ p₀ cl, cl.held = true ∧ Join p₀ (cell W ℓ cl) g
  | _, _ => True

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {lb : SSA.Pool.Lbl 𝔸 W Fml}

private theorem _root_.SSA.Pool.EAct.tblStep (h : EAct sem T g lb T' g') : TblStep (sem := sem) lb T T' g := by
  cases h with
  | fork a Q hact hj =>
    cases hact with
    | fork _ _ hn _ => exact ⟨hn, rfl⟩
  | stop a Q pq hj ht hact =>
    cases hact with
    | stop _ Q' _ ht' _ hj' =>
      refine Or.inl ⟨Q', ht', rfl, ?_⟩
      obtain ⟨x, hx⟩ := Sub.of_join_left hj'
      exact Sub.trans ⟨x, hx⟩ (Sub.of_join_left hj)
  | gone a Q pq hj ht hq => exact Or.inr ⟨ht, rfl⟩
  | node hpl hact =>
    cases hact with
    | fork => exact hpl.elim
    | stop => exact hpl.elim
    | join a Q pq hj ht hj' => exact ⟨Q, ht, rfl⟩
    | detach a Q e hj hemp ht he => exact ⟨Q, e, ht, he, rfl⟩
    | newlock ℓ R pR hP hn hR hj hj' => exact ⟨hn, rfl, Sub.of_join_left hj, hR⟩
    | acquire ℓ cl r hheld hj ht hj₁ hj' => exact ⟨cl.fml, ht, rfl⟩
    | release ℓ cl pR hheld hj ht hR hj₁ hj' =>
      exact ⟨cl.fml, ht, rfl, Sub.trans (Sub.of_join_left hj₁) (Sub.of_join_left hj)⟩
    | destroy ℓ R r hj ht hj' => exact ⟨R, ht, rfl⟩

private theorem _root_.SSA.Pool.EAct.entTok (h : EAct sem T g lb T' g') : EntTok lb g := by
  cases h with
  | fork a Q hact hj => trivial
  | stop a Q pq hj ht hact => exact ⟨_, Q, hj⟩
  | gone a Q pq hj ht hq => exact ⟨_, Q, hj⟩
  | node hpl hact =>
    cases hact with
    | fork => exact hpl.elim
    | stop => exact hpl.elim
    | join a Q pq hj ht hj' => exact ⟨_, Q, hj⟩
    | detach a Q e hj hemp ht he => exact ⟨_, Q, hj⟩
    | newlock ℓ R pR hP hn hR hj hj' => trivial
    | acquire ℓ cl r hheld hj ht hj₁ hj' => exact ⟨_, cl, hj⟩
    | release ℓ cl pR hheld hj ht hR hj₁ hj' => exact ⟨_, cl, hheld, hj⟩
    | destroy ℓ R r hj ht hj' => exact ⟨_, _, hj⟩

private theorem EntTok.mem (h : EntTok lb g) (hm : lb.made = ∅) : (Lbl.ent lb) ∈ tkn g := by
  cases lb with
  | fork a Q => simp [Lbl.made] at hm
  | newlock ℓ R r => simp [Lbl.made] at hm
  | stop a p => obtain ⟨g₁, Q, hj⟩ := h; exact tkn_right hj (by simp [tkn_eq_tk]; rfl)
  | join a p => obtain ⟨g₁, Q, hj⟩ := h; exact tkn_right hj (by simp [tkn_eq_tk]; rfl)
  | detach a => obtain ⟨g₁, Q, hj⟩ := h; exact tkn_right hj (by simp [tkn_eq_tk]; rfl)
  | acquire ℓ r => obtain ⟨g₁, Q, hj⟩ := h; exact tkn_right hj (by simp [tkn_eq_tk]; rfl)
  | destroy ℓ r => obtain ⟨g₁, Q, hj⟩ := h; exact tkn_right hj (by simp [tkn_eq_tk]; rfl)
  | release ℓ r => obtain ⟨g₁, Q, -, hj⟩ := h; exact tkn_right hj (by simp [tkn_eq_tk]; rfl)

private theorem cells_at_hdl {a c : Part 𝔸 W Fml} {t : 𝔸} {Q : Fml} (h : Join a (hdl W t Q) c)
    (n : 𝔸) : c.2.2.1.val n = a.2.2.1.val n := by
  have := cells_at h n
  have e : (hdl W t Q : Part 𝔸 W Fml).2.2.1.val n = none := rfl
  rw [e] at this
  exact OJoin.none_right_iff.1 this

private theorem cells_emp (n : 𝔸) : (emp : Part 𝔸 W Fml).2.2.1.val n = none := rfl

private theorem _root_.SSA.Pool.EAct.tkn_sub (h : EAct sem T g lb T' g') : tkn g' ⊆ tkn g ∪ lb.names := by
  intro x hx
  simp only [tkn_eq_tk] at hx ⊢
  cases h with
  | fork a Q hact hj =>
    cases hact with
    | fork _ _ hn hj0 =>
      rw [tk_join hj, tk_join hj0] at hx
      simp only [tk_hdl, tk_runTok, Lbl.names, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto
  | stop a Q pq hj ht hact =>
    cases hact with
    | stop _ Q' _ ht' _ hj' =>
      exact Finset.mem_union_left _ (tk_subset_left hj (tk_subset_right hj' hx))
  | gone a Q pq hj ht hq => exact Finset.mem_union_left _ (tk_subset_left hj hx)
  | node hpl hact =>
    cases hact with
    | fork => exact hpl.elim
    | stop => exact hpl.elim
    | join a Q pq hj ht hj' =>
      have hs := tk_subset_supp_part pq
      rw [tk_join hj'] at hx
      simp only [Lbl.names, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (tk_subset_left hj hx)
      · exact Or.inr (Or.inr (hs hx))
    | detach a Q e hj hemp ht he => exact Finset.mem_union_left _ (tk_subset_left hj hx)
    | newlock ℓ R pR hP hn hR hj hj' =>
      rw [tk_join hj'] at hx
      simp only [tk_cell, Lbl.names, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (tk_subset_right hj hx)
      · exact Or.inr (Or.inl hx)
    | acquire ℓ cl r hheld hj ht hj₁ hj' =>
      have hs := tk_subset_supp_part r
      rw [tk_join hj', tk_join hj₁] at hx
      simp only [tk_cell, Lbl.names, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (tk_subset_left hj hx)
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (hs hx))
    | release ℓ cl pR hheld hj ht hR hj₁ hj' =>
      rw [tk_join hj'] at hx
      simp only [tk_cell, Lbl.names, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (tk_subset_left hj (tk_subset_right hj₁ hx))
      · exact Or.inr (Or.inl hx)
    | destroy ℓ R r hj ht hj' =>
      have hs := tk_subset_supp_part r
      rw [tk_join hj'] at hx
      simp only [Lbl.names, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (tk_subset_left hj hx)
      · exact Or.inr (Or.inr (hs hx))

private theorem _root_.SSA.Pool.EAct.tkn_sub' (h : EAct sem T g lb T' g') : tkn g' ⊆ tkn g ∪ lb.made ∪ tkn (Lbl.takes lb) := by
  intro x hx
  simp only [tkn_eq_tk] at hx ⊢
  cases h with
  | fork a Q hact hj =>
    cases hact with
    | fork _ _ hn hj0 =>
      rw [tk_join hj, tk_join hj0] at hx
      simp only [tk_hdl, tk_runTok, Lbl.made, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto
  | stop a Q pq hj ht hact =>
    cases hact with
    | stop _ Q' _ ht' _ hj' =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (tk_subset_left hj (tk_subset_right hj' hx)))
  | gone a Q pq hj ht hq =>
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (tk_subset_left hj hx))
  | node hpl hact =>
    cases hact with
    | fork => exact hpl.elim
    | stop => exact hpl.elim
    | join a Q pq hj ht hj' =>
      rw [tk_join hj'] at hx
      simp only [Lbl.takes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl (tk_subset_left hj hx))
      · exact Or.inr hx
    | detach a Q e hj hemp ht he =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (tk_subset_left hj hx))
    | newlock ℓ R pR hP hn hR hj hj' =>
      rw [tk_join hj'] at hx
      simp only [tk_cell, Lbl.made, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl (tk_subset_right hj hx))
      · exact Or.inl (Or.inr hx)
    | acquire ℓ cl r hheld hj ht hj₁ hj' =>
      have hℓ : ℓ ∈ tk g := tk_subset_right hj (by simp)
      rw [tk_join hj', tk_join hj₁] at hx
      simp only [tk_cell, Lbl.takes, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with (hx | rfl) | hx
      · exact Or.inl (Or.inl (tk_subset_left hj hx))
      · exact Or.inl (Or.inl hℓ)
      · exact Or.inr hx
    | release ℓ cl pR hheld hj ht hR hj₁ hj' =>
      have hℓ : ℓ ∈ tk g := tk_subset_right hj (by simp)
      rw [tk_join hj'] at hx
      simp only [tk_cell, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | rfl
      · exact Or.inl (Or.inl (tk_subset_left hj (tk_subset_right hj₁ hx)))
      · exact Or.inl (Or.inl hℓ)
    | destroy ℓ R r hj ht hj' =>
      rw [tk_join hj'] at hx
      simp only [Lbl.takes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl (tk_subset_left hj hx))
      · exact Or.inr hx

private theorem _root_.SSA.Pool.EAct.supp_sub (h : EAct sem T g lb T' g') :
    supp (𝔸 := 𝔸) g'.2 ⊆ supp g.2 ∪ lb.names := by
  intro x hx
  cases h with
  | fork a Q hact hj =>
    cases hact with
    | fork _ _ hn hj0 =>
      rw [supp_tok_join hj, supp_tok_join hj0] at hx
      have h1 := (supp2_sub_supp (hdl W a Q)).trans (supp_hdl_sub a Q)
      have h2 := (supp2_sub_supp (runTok W a Q)).trans (supp_runTok_sub a Q)
      simp only [Lbl.names, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl hx
      · exact Or.inr (Finset.mem_union.1 (h1 hx))
      · exact Or.inr (Finset.mem_union.1 (h2 hx))
  | stop a Q pq hj ht hact =>
    cases hact with
    | stop _ Q' _ ht' _ hj' =>
      exact Finset.mem_union_left _ (supp_tok_left hj (supp_tok_right hj' hx))
  | gone a Q pq hj ht hq => exact Finset.mem_union_left _ (supp_tok_left hj hx)
  | node hpl hact =>
    cases hact with
    | fork => exact hpl.elim
    | stop => exact hpl.elim
    | join a Q pq hj ht hj' =>
      have hs := supp2_sub_supp pq
      rw [supp_tok_join hj'] at hx
      simp only [Lbl.names, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (supp_tok_left hj hx)
      · exact Or.inr (Or.inr (hs hx))
    | detach a Q e hj hemp ht he => exact Finset.mem_union_left _ (supp_tok_left hj hx)
    | newlock ℓ R pR hP hn hR hj hj' =>
      have hs := (supp2_sub_supp (cell W ℓ (LCell.full false R))).trans
        (supp_cell_full_sub ℓ false R)
      rw [supp_tok_join hj'] at hx
      simp only [Lbl.names, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (supp_tok_right hj hx)
      · have := hs hx
        simp only [Finset.mem_union, Finset.mem_singleton] at this
        tauto
    | acquire ℓ cl r hheld hj ht hj₁ hj' =>
      have hs := supp2_sub_supp r
      have hc := supp_cell_setHeld (W := W) ℓ cl true
      rw [supp_tok_join hj', supp_tok_join hj₁] at hx
      simp only [Lbl.names, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (supp_tok_left hj hx)
      · exact Or.inl (supp_tok_right hj (hc hx))
      · exact Or.inr (Or.inr (hs hx))
    | release ℓ cl pR hheld hj ht hR hj₁ hj' =>
      have hc := supp_cell_setHeld (W := W) ℓ cl false
      rw [supp_tok_join hj'] at hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ (supp_tok_left hj (supp_tok_right hj₁ hx))
      · exact Finset.mem_union_left _ (supp_tok_right hj (hc hx))
    | destroy ℓ R r hj ht hj' =>
      have hs := supp2_sub_supp r
      rw [supp_tok_join hj'] at hx
      simp only [Lbl.names, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (supp_tok_left hj hx)
      · exact Or.inr (Or.inr (hs hx))

private theorem _root_.SSA.Pool.EAct.cells (h : EAct sem T g lb T' g') (n : 𝔸) (hn : (Lbl.IsLk lb) → n ≠ (Lbl.ent lb)) :
    ∃ c gv : Option (LCell Fml), OJoin c gv (g.2.2.1.val n) ∧
      OJoin c ((Lbl.takes lb).2.2.1.val n) (g'.2.2.1.val n) ∧
      (gv = none ∨ gv = (Lbl.gives lb).2.2.1.val n) := by
  cases h with
  | fork a Q hact hj =>
    cases hact with
    | fork _ _ hn' hj0 =>
      refine ⟨g.2.2.1.val n, none, OJoin.none_right _, ?_, Or.inl rfl⟩
      rw [cells_at_runTok hj, cells_at_hdl hj0]
      exact OJoin.none_right _
  | stop a Q pq hj ht hact =>
    cases hact with
    | stop _ Q' _ ht' _ hj' =>
      refine ⟨g'.2.2.1.val n, pq.2.2.1.val n, ?_, OJoin.none_right _, Or.inr rfl⟩
      rw [cells_at_runTok hj]
      exact OJoin.comm (cells_at hj' n)
  | gone a Q pq hj ht hq =>
    refine ⟨g.2.2.1.val n, none, OJoin.none_right _, ?_, Or.inl rfl⟩
    rw [cells_at_runTok hj]
    exact OJoin.none_right _
  | node hpl hact =>
    cases hact with
    | fork => exact hpl.elim
    | stop => exact hpl.elim
    | join a Q pq hj ht hj' =>
      refine ⟨g.2.2.1.val n, none, OJoin.none_right _, ?_, Or.inl rfl⟩
      rw [cells_at_hdl hj]
      exact cells_at hj' n
    | detach a Q e hj hemp ht he =>
      refine ⟨g.2.2.1.val n, none, OJoin.none_right _, ?_, Or.inl rfl⟩
      rw [cells_at_hdl hj]
      exact OJoin.none_right _
    | newlock ℓ R pR hP hn' hR hj hj' =>
      have hnℓ : n ≠ ℓ := hn trivial
      refine ⟨g'.2.2.1.val n, pR.2.2.1.val n, ?_, OJoin.none_right _, Or.inr rfl⟩
      rw [cells_at_of_ne hj' hnℓ]
      exact OJoin.comm (cells_at hj n)
    | acquire ℓ cl r hheld hj ht hj₁ hj' =>
      have hnℓ : n ≠ ℓ := hn trivial
      refine ⟨g.2.2.1.val n, none, OJoin.none_right _, ?_, Or.inl rfl⟩
      have e1 := cells_at_of_ne hj hnℓ
      have e2 := cells_at_of_ne hj₁ hnℓ
      have := cells_at hj' n
      rw [e2, ← e1] at this
      exact this
    | release ℓ cl pR hheld hj ht hR hj₁ hj' =>
      have hnℓ : n ≠ ℓ := hn trivial
      refine ⟨g'.2.2.1.val n, pR.2.2.1.val n, ?_, OJoin.none_right _, Or.inr rfl⟩
      rw [cells_at_of_ne hj hnℓ, cells_at_of_ne hj' hnℓ]
      exact OJoin.comm (cells_at hj₁ n)
    | destroy ℓ R r hj ht hj' =>
      have hnℓ : n ≠ ℓ := hn trivial
      refine ⟨g.2.2.1.val n, none, OJoin.none_right _, ?_, Or.inl rfl⟩
      rw [cells_at_of_ne hj hnℓ]
      exact cells_at hj' n

private theorem TblStep.lk_eq (h : TblStep (sem := sem) lb T T' g) {n : 𝔸} (hn : (Lbl.IsLk lb) → n ≠ (Lbl.ent lb)) :
    T'.lk.val n = T.lk.val n := by
  cases lb with
  | fork a Q => obtain ⟨-, rfl⟩ := h; rfl
  | stop a p =>
    rcases h with ⟨Q, -, rfl, -⟩ | ⟨-, rfl⟩ <;> rfl
  | join a p => obtain ⟨Q, -, rfl⟩ := h; rfl
  | detach a => obtain ⟨Q, e, -, -, rfl⟩ := h; rfl
  | newlock ℓ R r =>
    obtain ⟨-, rfl, -⟩ := h
    exact FMap.val_insert_of_ne _ (hn trivial) _
  | acquire ℓ r =>
    obtain ⟨R, -, rfl⟩ := h
    exact FMap.val_insert_of_ne _ (hn trivial) _
  | release ℓ r =>
    obtain ⟨R, -, rfl, -⟩ := h
    exact FMap.val_insert_of_ne _ (hn trivial) _
  | destroy ℓ r =>
    obtain ⟨R, -, rfl⟩ := h
    exact FMap.val_erase_of_ne _ (hn trivial)

private theorem TblStep.th_eq (h : TblStep (sem := sem) lb T T' g) {n : 𝔸} (hn : ¬ (Lbl.IsLk lb) → n ≠ (Lbl.ent lb)) :
    T'.th.val n = T.th.val n := by
  cases lb with
  | fork a Q =>
    obtain ⟨-, rfl⟩ := h
    exact FMap.val_insert_of_ne _ (hn (by simp [Lbl.IsLk])) _
  | stop a p =>
    rcases h with ⟨Q, -, rfl, -⟩ | ⟨-, rfl⟩
    · exact FMap.val_insert_of_ne _ (hn (by simp [Lbl.IsLk])) _
    · rfl
  | join a p =>
    obtain ⟨Q, -, rfl⟩ := h
    exact FMap.val_erase_of_ne _ (hn (by simp [Lbl.IsLk]))
  | detach a =>
    obtain ⟨Q, e, -, -, rfl⟩ := h
    exact FMap.val_erase_of_ne _ (hn (by simp [Lbl.IsLk]))
  | newlock ℓ R r => obtain ⟨-, rfl, -⟩ := h; rfl
  | acquire ℓ r => obtain ⟨R, -, rfl⟩ := h; rfl
  | release ℓ r => obtain ⟨R, -, rfl, -⟩ := h; rfl
  | destroy ℓ r => obtain ⟨R, -, rfl⟩ := h; rfl

private theorem TblStep.dom_sub (h : TblStep (sem := sem) lb T T' g) :
    T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ lb.made := by
  intro x hx
  cases lb with
  | fork a Q =>
    obtain ⟨-, rfl⟩ := h
    simp only [Tbl.thIns, FMap.dom_insert, Lbl.made, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    tauto
  | stop a p =>
    rcases h with ⟨Q, hQ, rfl, -⟩ | ⟨-, rfl⟩
    · have := FMap.mem_dom_of_eq_some hQ
      simp only [Tbl.thIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hx | rfl | hx <;> tauto
    · exact Finset.mem_union_left _ hx
  | join a p =>
    obtain ⟨Q, -, rfl⟩ := h
    simp only [Tbl.thDel, FMap.dom_erase, Finset.mem_union, Finset.mem_erase] at hx ⊢
    tauto
  | detach a =>
    obtain ⟨Q, e, -, -, rfl⟩ := h
    simp only [Tbl.thDel, FMap.dom_erase, Finset.mem_union, Finset.mem_erase] at hx ⊢
    tauto
  | newlock ℓ R r =>
    obtain ⟨-, rfl, -⟩ := h
    simp only [Tbl.lkIns, FMap.dom_insert, Lbl.made, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    tauto
  | acquire ℓ r =>
    obtain ⟨R, hR, rfl⟩ := h
    have := FMap.mem_dom_of_eq_some hR
    simp only [Tbl.lkIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hx ⊢
    rcases hx with (rfl | hx) | hx <;> tauto
  | release ℓ r =>
    obtain ⟨R, hR, rfl, -⟩ := h
    have := FMap.mem_dom_of_eq_some hR
    simp only [Tbl.lkIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hx ⊢
    rcases hx with (rfl | hx) | hx <;> tauto
  | destroy ℓ r =>
    obtain ⟨R, -, rfl⟩ := h
    simp only [Tbl.lkDel, FMap.dom_erase, Finset.mem_union, Finset.mem_erase] at hx ⊢
    tauto

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

private theorem supp_lk_part {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {s : Finset 𝔸} {ℓ : 𝔸}
    {R : Fml} {e : LockE (Part 𝔸 W Fml)} (h : Supports (↑s : Set 𝔸) σ)
    (ht : σ.lk.val ℓ = some (R, e)) : supp e.part ⊆ s := by
  obtain ⟨-, -, he⟩ := Tbl.supports_lk (Cfg.supports_tbl h) ht
  cases e with
  | free r => exact LockE.supp_of_free he
  | held => rw [show (LockE.held : LockE (Part 𝔸 W Fml)).part = emp from rfl, supp_emp]
            exact Finset.empty_subset _

private theorem supp_th_part {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {s : Finset 𝔸} {a : 𝔸}
    {Q : Fml} {e : ThrE (Part 𝔸 W Fml)} (h : Supports (↑s : Set 𝔸) σ)
    (ht : σ.th.val a = some (Q, e)) : supp e.part ⊆ s := by
  obtain ⟨-, -, he⟩ := Tbl.supports_th (Cfg.supports_tbl h) ht
  cases e with
  | stopped r => exact ThrE.supp_of_stopped he
  | running => rw [show (ThrE.running : ThrE (Part 𝔸 W Fml)).part = emp from rfl, supp_emp]
               exact Finset.empty_subset _

private theorem cfg_dom_sub {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {s : Finset 𝔸}
    (h : Supports (↑s : Set 𝔸) σ) :
    σ.lk.dom ⊆ s ∧ σ.th.dom ⊆ s ∧ σ.pool.dom ⊆ s ∧ σ.tok.dom ⊆ s ∧ σ.out.dom ⊆ s := by
  obtain ⟨hT, hp, ho, -, hk⟩ := Cfg.supports_iff.1 h
  obtain ⟨hl, hth⟩ := Tbl.supports_iff.1 hT
  exact ⟨FMap.dom_subset_of_supports hl, FMap.dom_subset_of_supports hth,
    FMap.dom_subset_of_supports hp, FMap.dom_subset_of_supports hk, FMap.dom_subset_of_supports ho⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem ojoin_excl_none {β : Type u} {a b c : Option (Excl β)} (h : OJoin a b c) (ha : a ≠ none) :
    b = none := by
  cases a with
  | none => exact absurd rfl ha
  | some a =>
    cases b with
    | none => rfl
    | some b => exact absurd h ojoin_excl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem ojoin_full_none {b c : Option (LCell Fml)} {t : Bool} {R : Fml}
    (h : OJoin (some (LCell.full t R)) b c) : b = none := by
  cases b with
  | none => rfl
  | some b =>
    cases c with
    | none => exact absurd h OJoin.not_some_some_none
    | some c => exact absurd (Cell.cjoin_comm (OJoin.some_iff.1 h)) LCell.not_cjoin_full

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem park_apart {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} {gL : Part 𝔸 W Fml}
    (hr : ∃ r₀ : Part 𝔸 W Fml, Join r₀ x.park x.pool.rest)
    (hp : BigJoin (x.pool.part gL) x.pool.slots x.prod) : ∃ d, Join x.park gL d := by
  obtain ⟨r₀, hr₀⟩ := hr
  obtain ⟨c, -, hc, -⟩ := bj_pair hp Cfg.rest_mem_slots Cfg.env_mem_slots (fun h => by cases h)
  obtain ⟨bc, hbc, -⟩ := join_assoc hr₀ hc
  exact ⟨bc, hbc⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem move_cases {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} (hl : LRel NoRes l l₀) (hmv : Move sem σ g l σ₁ g₁) :
    (σ₁ = σ ∧ l = .quiet ∧ l₀ = .quiet ∧ g₁.2 = g.2) ∨
      ∃ (lb : SSA.Pool.Lbl 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), σ₁ = σ.withTbl T' ∧ l = .node lb ∧
        l₀ = .node lb ∧ EAct sem σ.toTbl g lb T' g₁ := by
  cases hl with
  | quiet =>
    cases hmv with
    | quiet h => exact Or.inl ⟨rfl, rfl, rfl, h⟩
  | node lb =>
    cases hmv with
    | node hact _ => exact Or.inr ⟨lb, _, rfl, rfl, rfl, hact⟩
  | cont t p o hx => exact hx.elim

omit [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
omit [Infinite 𝔸] in
private theorem tkn_shown_sub {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) : tkn x.shown ⊆ tkn x.prod := by
  intro a ha
  simp only [tkn, LzSt.shown, markHeld, stripTok, FMap.mapOn, FMap.without, Finset.mem_union,
    Finset.mem_sdiff] at ha ⊢
  tauto

private theorem hdls_at {a b c : Part 𝔸 W Fml} (h : Join a b c) (n : 𝔸) :
    OJoin (a.2.1.val n) (b.2.1.val n) (c.2.1.val n) :=
  FMap.join_iff.1 (part_join_iff.1 h).2.1 n

private theorem runs_at {a b c : Part 𝔸 W Fml} (h : Join a b c) (n : 𝔸) :
    OJoin (a.2.2.2.val n) (b.2.2.2.val n) (c.2.2.2.val n) :=
  FMap.join_iff.1 (part_join_iff.1 h).2.2.2 n

private theorem _root_.SSA.Pool.TAct.tblStep {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {lb : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p lb T' p') : TblStep (sem := sem) lb T T' p := by
  cases h with
  | fork a Q hn _ => exact ⟨hn, rfl⟩
  | stop a Q pq ht _ hj => exact Or.inl ⟨Q, ht, rfl, Sub.of_join_left hj⟩
  | join a Q pq hj ht hj' => exact ⟨Q, ht, rfl⟩
  | detach a Q e hj hemp ht he => exact ⟨Q, e, ht, he, rfl⟩
  | newlock ℓ R pR hP hn hR hj hj' => exact ⟨hn, rfl, Sub.of_join_left hj, hR⟩
  | acquire ℓ cl r hheld hj ht hj₁ hj' => exact ⟨cl.fml, ht, rfl⟩
  | release ℓ cl pR hheld hj ht hR hj₁ hj' =>
    exact ⟨cl.fml, ht, rfl, Sub.trans (Sub.of_join_left hj₁) (Sub.of_join_left hj)⟩
  | destroy ℓ R r hj ht hj' => exact ⟨R, ht, rfl⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem _root_.SSA.Pool.Step.facts {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g t B N σ') :
    σ'.pool.dom ⊆ σ.pool.dom ∪ B ∧ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom ∧
      σ'.lk.dom ∪ σ'.th.dom ⊆ σ.lk.dom ∪ σ.th.dom ∪ B := by
  have tdom : ∀ {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {lb : SSA.Pool.Lbl 𝔸 W Fml},
      TAct sem T p lb T' p' → T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ lb.made :=
    fun hact => hact.tblStep.dom_sub
  cases h with
  | base ht _ _ _ _ =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, subset_refl _ |>.trans Finset.subset_union_right, Finset.subset_union_left⟩
    intro a ha
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact Finset.mem_union_left _ this
    · exact Finset.mem_union_left _ ha
  | @fork P Q κ p pc pp pp' z a T' ht _ _ _ _ _ hact _ _ =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, Finset.subset_union_right, (tdom hact).trans (by simp [Lbl.made])⟩
    intro b hb
    simp only [Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at hb
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases hb with rfl | rfl | hb
    · exact Or.inl this
    · exact Or.inr rfl
    · exact Or.inl hb
  | stop ht _ hth _ =>
    refine ⟨?_, Finset.subset_union_right, ?_⟩
    · intro a ha
      simp only [Cfg.dropTok, Cfg.dropThr, Cfg.withTbl, FMap.dom_erase, Finset.mem_erase] at ha
      exact Finset.mem_union_left _ ha.2
    · have := FMap.mem_dom_of_eq_some hth
      intro a ha
      simp only [Cfg.dropTok, Cfg.dropThr, Cfg.withTbl, Tbl.thIns, FMap.dom_insert,
        Finset.mem_union, Finset.mem_insert] at ha ⊢
      rcases ha with ha | rfl | ha <;> tauto
  | stopRest ht _ _ _ _ =>
    refine ⟨?_, Finset.subset_union_right, Finset.subset_union_left⟩
    intro a ha
    simp only [Cfg.dropTok, Cfg.dropThr, Cfg.setRest, FMap.dom_erase, Finset.mem_erase] at ha
    exact Finset.mem_union_left _ ha.2
  | ret ht =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, ?_, Finset.subset_union_left⟩
    · intro a ha
      simp only [Cfg.putOut, Cfg.dropThr, FMap.dom_erase, Finset.mem_erase] at ha
      exact Finset.mem_union_left _ ha.2
    · intro a ha
      simp only [Cfg.putOut, Cfg.dropThr, FMap.dom_insert, Finset.mem_insert, Finset.mem_union] at ha ⊢
      rcases ha with rfl | ha
      · exact Or.inl this
      · exact Or.inr ha
  | join ht hact =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, Finset.subset_union_right, (tdom hact).trans (by simp [Lbl.made])⟩
    intro a ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact Finset.mem_union_left _ this
    · exact Finset.mem_union_left _ ha
  | detach ht hact =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, Finset.subset_union_right, (tdom hact).trans (by simp [Lbl.made])⟩
    intro a ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact Finset.mem_union_left _ this
    · exact Finset.mem_union_left _ ha
  | newlock ht hact =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, Finset.subset_union_right, (tdom hact).trans (by simp [Lbl.made])⟩
    intro a ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact Finset.mem_union_left _ this
    · exact Finset.mem_union_left _ ha
  | acquire ht hact =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, Finset.subset_union_right, (tdom hact).trans (by simp [Lbl.made])⟩
    intro a ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact Finset.mem_union_left _ this
    · exact Finset.mem_union_left _ ha
  | release ht hact =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, Finset.subset_union_right, (tdom hact).trans (by simp [Lbl.made])⟩
    intro a ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact Finset.mem_union_left _ this
    · exact Finset.mem_union_left _ ha
  | destroy ht hact =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, Finset.subset_union_right, (tdom hact).trans (by simp [Lbl.made])⟩
    intro a ha
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact Finset.mem_union_left _ this
    · exact Finset.mem_union_left _ ha

private theorem _root_.SSA.Pool.BStep.facts {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ t B N l σ') (hm : l.made = ∅) :
    σ'.pool.dom ⊆ σ.pool.dom ∧ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom ∧ σ'.toTbl = σ.toTbl := by
  cases h with
  | base ht _ _ _ _ _ _ =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, Finset.subset_union_right, rfl⟩
    intro a ha
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact this
    · exact ha
  | fork => exact (Finset.singleton_ne_empty _ hm).elim
  | stop ht _ _ =>
    refine ⟨?_, Finset.subset_union_right, rfl⟩
    intro a ha
    simp only [Cfg.dropTok, Cfg.dropThr, FMap.dom_erase, Finset.mem_erase] at ha
    exact ha.2
  | stopRest ht _ _ _ =>
    refine ⟨?_, Finset.subset_union_right, rfl⟩
    intro a ha
    simp only [Cfg.dropTok, Cfg.dropThr, Cfg.setRest, FMap.dom_erase, Finset.mem_erase] at ha
    exact ha.2
  | ret ht =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, ?_, rfl⟩
    · intro a ha
      simp only [Cfg.putOut, Cfg.dropThr, FMap.dom_erase, Finset.mem_erase] at ha
      exact ha.2
    · intro a ha
      simp only [Cfg.putOut, Cfg.dropThr, FMap.dom_insert, Finset.mem_insert, Finset.mem_union] at ha ⊢
      rcases ha with rfl | ha
      · exact Or.inl this
      · exact Or.inr ha
  | node ht _ _ =>
    have := FMap.mem_dom_of_eq_some ht
    refine ⟨?_, Finset.subset_union_right, rfl⟩
    intro a ha
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact this
    · exact ha

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem _root_.SSA.Pool.Step.disj {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    {t : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g t B N σ') (hd : Disjoint σ.pool.dom σ.out.dom) :
    Disjoint σ'.pool.dom σ'.out.dom := by
  have hd' := Finset.disjoint_left.1 hd
  refine Finset.disjoint_left.2 fun a ha hb => ?_
  cases h with
  | base ht =>
    have := FMap.mem_dom_of_eq_some ht
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · exact hd' this hb
    · exact hd' ha hb
  | fork ht _ _ _ _ hao =>
    have := FMap.mem_dom_of_eq_some ht
    simp only [Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at ha hb
    rcases ha with rfl | rfl | ha
    · exact hd' this hb
    · exact hao hb
    · exact hd' ha hb
  | stop =>
    simp only [Cfg.dropTok, Cfg.dropThr, Cfg.withTbl, FMap.dom_erase, Finset.mem_erase] at ha hb
    exact hd' ha.2 hb
  | stopRest =>
    simp only [Cfg.dropTok, Cfg.dropThr, Cfg.setRest, FMap.dom_erase, Finset.mem_erase] at ha hb
    exact hd' ha.2 hb
  | ret =>
    simp only [Cfg.putOut, Cfg.dropThr, FMap.dom_erase, FMap.dom_insert, Finset.mem_erase,
      Finset.mem_insert] at ha hb
    rcases hb with rfl | hb
    · exact ha.1 rfl
    · exact hd' ha.2 hb
  | join ht | detach ht | newlock ht | acquire ht | release ht | destroy ht =>
    have := FMap.mem_dom_of_eq_some ht
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · exact hd' this hb
    · exact hd' ha hb

private theorem _root_.SSA.Pool.BStep.disj {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ t B N l σ') (hm : l.made = ∅)
    (hd : Disjoint σ.pool.dom σ.out.dom) : Disjoint σ'.pool.dom σ'.out.dom := by
  have hd' := Finset.disjoint_left.1 hd
  refine Finset.disjoint_left.2 fun a ha hb => ?_
  cases h with
  | base ht | node ht =>
    have := FMap.mem_dom_of_eq_some ht
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · exact hd' this hb
    · exact hd' ha hb
  | fork => exact (Finset.singleton_ne_empty _ hm).elim
  | stop =>
    simp only [Cfg.dropTok, Cfg.dropThr, FMap.dom_erase, Finset.mem_erase] at ha hb
    exact hd' ha.2 hb
  | stopRest =>
    simp only [Cfg.dropTok, Cfg.dropThr, Cfg.setRest, FMap.dom_erase, Finset.mem_erase] at ha hb
    exact hd' ha.2 hb
  | ret =>
    simp only [Cfg.putOut, Cfg.dropThr, FMap.dom_erase, FMap.dom_insert, Finset.mem_erase,
      Finset.mem_insert] at ha hb
    rcases hb with rfl | hb
    · exact ha.1 rfl
    · exact hd' ha.2 hb

omit [Infinite 𝔸] in
private theorem bf_sub (B V : Finset 𝔸) : B ⊆ B \ V ∪ V := fun a ha => by
  by_cases h : a ∈ V
  · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨ha, h⟩)

private theorem _root_.SSA.SC.Pool.LbThr.facts (H : BackHyp M sem E fz own G) {x x' : LibSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸}
    {l₀ : MvLbl 𝔸 W Fml Y} (h : LbThr M sem E x B N l₀ x') :
    BigJoin (x'.pool.part (E.part x'.env)) x'.pool.slots x'.prod ∧ x'.free ⊆ x.free ∧
    (x'.priv = x.priv ∨ (l₀ = .quiet ∧ x'.priv ⊆ x.priv ∪ B ∪ x.free)) ∧
    x'.pool.pool.dom ⊆ x.pool.pool.dom ∪ B ∪ x.free ∧
    x'.pool.pool.dom ∪ x'.pool.out.dom ⊆ x.pool.pool.dom ∪ x.pool.out.dom ∪ B ∪ x.free ∧
    x'.pool.lk.dom ∪ x'.pool.th.dom ⊆ x.pool.lk.dom ∪ x.pool.th.dom ∪ B ∪ x.free ∧
    (∀ s : Finset 𝔸, Supports (↑s : Set 𝔸) x.pool → Supports (↑s : Set 𝔸) x.env →
      ∃ Bf : Finset 𝔸, Bf ⊆ B ∪ x.free ∧ Disjoint Bf x'.free ∧
        Supports (↑(s ∪ G ∪ Bf ∪ l₀.given) : Set 𝔸) x'.pool ∧
        Supports (↑(s ∪ G ∪ Bf ∪ l₀.given) : Set 𝔸) x'.env ∧
        l₀.names ⊆ s ∪ G ∪ Bf ∪ l₀.given) ∧
    l₀.made ⊆ B ∧
    (x.pool.lk.dom ∪ x.pool.th.dom ⊆ x.priv ∧ Disjoint x.pool.pool.dom x.pool.out.dom →
      x'.pool.lk.dom ∪ x'.pool.th.dom ⊆ x'.priv ∧ Disjoint x'.pool.pool.dom x'.pool.out.dom) := by
  have hmade0 := h.made_eq
  have hm0 : l₀.made ⊆ B := by rw [hmade0]; exact Finset.empty_subset _
  cases h with
  | @out σ₂ σ₂' g₁ g₁' q t B N V P l hbs hm _ hprod =>
    obtain ⟨f1, f2, f3⟩ := hbs.facts hm
    refine ⟨hprod, Finset.sdiff_subset, Or.inl rfl, ?_, ?_, ?_, ?_, hm0, ?_⟩
    · exact f1.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    · exact (Finset.union_subset (f1.trans Finset.subset_union_left) f2).trans
        (Finset.subset_union_left.trans Finset.subset_union_left)
    · show σ₂'.toTbl.lk.dom ∪ σ₂'.toTbl.th.dom ⊆ _
      rw [f3]
      exact Finset.subset_union_left.trans Finset.subset_union_left
    · intro s hσ hq
      obtain ⟨h1, h2⟩ := hbs.supports H.w1 H.pers H.noInv hσ
      have hsub : s ∪ B ∪ l₀.given ⊆ s ∪ G ∪ B ∪ l₀.given := by
        intro a; simp only [Finset.mem_union]; tauto
      refine ⟨B, bf_sub B V, Finset.disjoint_left.2 fun a ha ha' => (Finset.mem_sdiff.1 ha').2 ha,
        h1.mono (Finset.coe_subset.2 hsub), hq.mono (Finset.coe_subset.2 ?_),
        MvLbl.supports_iff.1 (h2.mono (Finset.coe_subset.2 hsub))⟩
      intro a; simp only [Finset.mem_union]; tauto
    · rintro ⟨o1, o2⟩
      refine ⟨?_, hbs.disj hm o2⟩
      show σ₂'.toTbl.lk.dom ∪ σ₂'.toTbl.th.dom ⊆ P
      rw [f3]; exact o1
  | @own σ₂ σ₂' g₁ g₁' q t B N V P hst hna _ hprod =>
    obtain ⟨f1, f2, f3⟩ := hst.facts
    have hb := bf_sub B V
    refine ⟨hprod, Finset.sdiff_subset, Or.inr ⟨rfl, ?_⟩, ?_, ?_, ?_, ?_, hm0, ?_⟩
    · intro a ha
      simp only [Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · tauto
      · have := hb ha; simp only [Finset.mem_union] at this; tauto
    · intro a ha
      have h' := f1 ha
      simp only [Finset.mem_union] at h' ⊢
      rcases h' with h' | h'
      · tauto
      · have := hb h'; simp only [Finset.mem_union] at this; tauto
    · intro a ha
      simp only [Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · rcases Finset.mem_union.1 (f1 ha) with h' | h'
        · tauto
        · have := hb h'; simp only [Finset.mem_union] at this; tauto
      · rcases Finset.mem_union.1 (f2 ha) with h' | h' <;> tauto
    · intro a ha
      rcases Finset.mem_union.1 (f3 ha) with h' | h'
      · simp only [Finset.mem_union] at h' ⊢; tauto
      · have := hb h'; simp only [Finset.mem_union] at this ⊢; tauto
    · intro s hσ hq
      have h1 := hst.supports_made H.w1 H.noInv H.pers hσ fun k v κ p hp => absurd hp (hna k v κ p)
      refine ⟨B, bf_sub B V, Finset.disjoint_left.2 fun a ha ha' => (Finset.mem_sdiff.1 ha').2 ha,
        h1.mono (Finset.coe_subset.2 ?_), hq.mono (Finset.coe_subset.2 ?_),
        Finset.empty_subset _⟩ <;>
      · intro a; simp only [Finset.mem_union]; tauto
    · rintro ⟨o1, o2⟩
      refine ⟨fun a ha => ?_, hst.disj o2⟩
      rcases Finset.mem_union.1 (f3 ha) with h' | h'
      · exact Finset.mem_union_left _ (o1 h')
      · exact Finset.mem_union_right _ h'

private theorem _root_.SSA.Pool.BsEnv.facts (H : BackHyp M sem E fz own G)
    {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N V : Finset 𝔸} {l₀ : MvLbl 𝔸 W Fml Y}
    {acc : Bool} (h : BsEnv sem E x B N l₀ acc x') (hBV : Disjoint B V) :
    BigJoin (x'.1.part (E.part x'.2.2)) x'.1.slots x'.2.1 ∧
    x'.1.pool.dom ⊆ x.1.pool.dom ∪ B ∪ V ∧
    x'.1.pool.dom ∪ x'.1.out.dom ⊆ x.1.pool.dom ∪ x.1.out.dom ∪ B ∪ V ∧
    x'.1.lk.dom ∪ x'.1.th.dom ⊆ x.1.lk.dom ∪ x.1.th.dom ∪ B ∪ V ∧
    (∀ s : Finset 𝔸, Supports (↑s : Set 𝔸) x.1 → Supports (↑s : Set 𝔸) x.2.2 →
      ∃ Bf : Finset 𝔸, Bf ⊆ B ∪ V ∧ Disjoint Bf V ∧
        Supports (↑(s ∪ G ∪ Bf ∪ l₀.given) : Set 𝔸) x'.1 ∧
        Supports (↑(s ∪ G ∪ Bf ∪ l₀.given) : Set 𝔸) x'.2.2 ∧
        l₀.names ⊆ s ∪ G ∪ Bf ∪ l₀.given) ∧
    (∀ P : Finset 𝔸, x.1.lk.dom ∪ x.1.th.dom ⊆ P ∧ Disjoint x.1.pool.dom x.1.out.dom →
      x'.1.lk.dom ∪ x'.1.th.dom ⊆ P ∧ Disjoint x'.1.pool.dom x'.1.out.dom) := by
  have hN := H.named
  have hs : ∀ A C : Finset 𝔸, A ⊆ C → A ⊆ C ∪ B ∪ V := fun A C h =>
    h.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hGs : ∀ s : Finset 𝔸, G ⊆ s ∪ G := fun _ => Finset.subset_union_right
  cases h with
  | @env σ₂ g₁ g₁' q q' B N _ acc hmE _ _ hprod =>
    refine ⟨hprod, hs _ _ subset_rfl, hs _ _ subset_rfl, hs _ _ subset_rfl, ?_, fun _ h => h⟩
    intro s hσ hq
    have hs' : s ⊆ s ∪ G ∪ B ∪ l₀.given := by intro a; simp only [Finset.mem_union]; tauto
    obtain ⟨h1, h2⟩ := hN.made (s ∪ G) q B N l₀ acc q' (hGs s)
      (hq.mono (Finset.coe_subset.2 Finset.subset_union_left)) hmE
    exact ⟨B, Finset.subset_union_left, hBV, hσ.mono (Finset.coe_subset.2 hs'), h1,
      MvLbl.supports_iff.1 h2⟩
  | @take σ₂ g₁ q q' B N acc t x r r' hmE hout hr hj hprod =>
    refine ⟨hprod, hs _ _ subset_rfl, hs _ _ ?_, hs _ _ subset_rfl, ?_, ?_⟩
    rotate_right
    · rintro P ⟨o1, o2⟩
      refine ⟨o1, Finset.disjoint_left.2 fun a ha hb => ?_⟩
      simp only [Cfg.dropTok, Cfg.dropOut, FMap.dom_erase, Finset.mem_erase] at ha hb
      exact Finset.disjoint_left.1 o2 ha hb.2
    · intro a ha
      simp only [Cfg.dropTok, Cfg.dropOut, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    intro s hσ hq
    have hs' : s ⊆ s ∪ G ∪ B ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given := by
      intro a; simp only [Finset.mem_union]; tauto
    obtain ⟨h1, -⟩ := hN.made (s ∪ G) q B N _ acc q' (hGs s)
      (hq.mono (Finset.coe_subset.2 Finset.subset_union_left)) hmE
    obtain ⟨hts, hxs, hrs⟩ := Cfg.supports_out hσ hout
    have hsub2 : s ∪ G ∪ B ∪ (MvLbl.cont t x r (σ₂.tok.val t) : MvLbl 𝔸 W Fml Y).given
        ⊆ s ∪ G ∪ B ∪ (MvLbl.quiet : MvLbl 𝔸 W Fml Y).given := by
      refine Finset.union_subset Finset.subset_union_left ?_
      exact (Finset.union_subset (Finset.singleton_subset_iff.2 hts)
        (Finset.union_subset hxs (Finset.union_subset hrs (Cfg.supp_tok_val hσ)))).trans hs'
    exact ⟨B, Finset.subset_union_left, hBV, Cfg.supports_dropTok
        (Cfg.supports_dropOut (hσ.mono (Finset.coe_subset.2 hs')) (Finset.mem_coe.2 (hs' hts)))
        (Finset.mem_coe.2 (hs' hts)),
      h1.mono (Finset.coe_subset.2 hsub2), Finset.empty_subset _⟩

private theorem backInv_env_core (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hl : LRel NoRes l l₀)
    (hm : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).move y.env B N l₀ acc x₁.env)
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots
      x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park)
    (hlib : BigJoin (x₁.env.pool.part (E.part x₁.env.env)) x₁.env.pool.slots x₁.env.prod)
    (hfree : x₁.env.free ⊆ y.env.free)
    (hpriv : x₁.env.priv = y.env.priv ∨
      (l₀ = .quiet ∧ x₁.env.priv ⊆ y.env.priv ∪ B ∪ y.env.free))
    (hthr : x₁.env.pool.pool.dom ⊆ y.env.pool.pool.dom ∪ B ∪ y.env.free)
    (hids : x₁.env.pool.pool.dom ∪ x₁.env.pool.out.dom ⊆
      y.env.pool.pool.dom ∪ y.env.pool.out.dom ∪ B ∪ y.env.free)
    (htbl : x₁.env.pool.lk.dom ∪ x₁.env.pool.th.dom ⊆
      y.env.pool.lk.dom ∪ y.env.pool.th.dom ∪ B ∪ y.env.free)
    (hsup : ∀ s : Finset 𝔸, Supports (↑s : Set 𝔸) y.env.pool → Supports (↑s : Set 𝔸) y.env.env →
      ∃ Bf : Finset 𝔸, Bf ⊆ B ∪ y.env.free ∧ Disjoint Bf x₁.env.free ∧
        Supports (↑(s ∪ G ∪ Bf ∪ l₀.given) : Set 𝔸) x₁.env.pool ∧
        Supports (↑(s ∪ G ∪ Bf ∪ l₀.given) : Set 𝔸) x₁.env.env ∧
        l₀.names ⊆ s ∪ G ∪ Bf ∪ l₀.given)
    (hmade : l₀.made ⊆ B)
    (hold : y.env.pool.lk.dom ∪ y.env.pool.th.dom ⊆ y.env.priv ∧
        Disjoint y.env.pool.pool.dom y.env.pool.out.dom →
      x₁.env.pool.lk.dom ∪ x₁.env.pool.th.dom ⊆ x₁.env.priv ∧
        Disjoint x₁.env.pool.pool.dom x₁.env.pool.out.dom) :
    BackInvRestAt M sem E own G gh D σ g z y B N l σ₁ g₁ x₁ := by
  intro hI hσD hyD hfit hlw hlw' hmv hfits hB hout hout₁ hg hg₁
  obtain ⟨p1, pr1, e1, w1, pv1, b1, sn1, pk1⟩ := x₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hkeep
  dsimp only at hm hok hprod hlib hfree hpriv hthr hids htbl hsup hlw' hg₁ hold ⊢
  have hOld := hold hI.libOld
  clear hold
  obtain ⟨hyP, hyPr, hyE, hyW, hyPv, -, hySn, hyPk⟩ := LzSt.supports_iff.1 hyD
  obtain ⟨hoP, hoPr, hoE, hoF, hoPv⟩ := LibSt.supports_iff.1 hyE
  have hBD : Disjoint B D := (Finset.disjoint_union_right.1 hB).1
  have hN : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).Named G :=
    SSA.SC.Pool.Env.Named.liberal H.w1 H.pers H.equiv H.noInv H.semEq H.named (fun _ _ _ h => h)
  have hGD : G ⊆ D := hI.seenG.trans hI.seenD
  have hBN : B ⊆ N := hN.known _ _ _ _ _ _ hm
  have hgiv : l₀.given = l.given ∧ l₀.names = l.names := by
    cases hl with
    | quiet => exact ⟨rfl, rfl⟩
    | node lb => exact ⟨rfl, rfl⟩
    | cont t p o hx => exact hx.elim
  have hgD : l.given ⊆ D := hmv.given_subset hσD
  obtain ⟨sc, hsc, hscd⟩ := hI.conf
  have hgsc : l.given ⊆ sc := hmv.given_subset hsc
  obtain ⟨sf, hGsf, hsfx, hsfseen, hsfw⟩ := hI.libFix
  have hfreeW : Disjoint y.env.free y.wait :=
    hsfw.mono_left (LibSt.supports_iff.1 hsfx).2.2.2.1
  obtain ⟨sL, hsLp, hsLe, hsLd⟩ := hI.libConf
  obtain ⟨Bf, hBf, hBfd, hsp1, hse1, hnm1⟩ := hsup sL hsLp hsLe
  have hwD : y.wait ⊆ D := hyW
  have hBw : Disjoint B y.wait := hBD.mono_right hwD
  have hBfree : Disjoint B y.env.free := hBD.mono_right hoF
  have hnamesD : l.names ⊆ D ∪ B := by
    obtain ⟨-, h2⟩ := hN.made D y.env B N l₀ acc e1 hGD hyE hm
    have h3 := MvLbl.supports_iff.1 h2
    rw [hgiv.1, hgiv.2] at h3
    intro a ha
    have := h3 ha
    simp only [Finset.mem_union] at this ⊢
    rcases this with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (hgD h)
  have hnFree : Disjoint l.names e1.free := by
    rw [← hgiv.2]
    refine Finset.disjoint_left.2 fun a ha haf => ?_
    have haf' := hfree haf
    have hx := hnm1 ha
    simp only [Finset.mem_union] at hx
    rcases hx with ((h | h) | h) | h
    · exact Finset.disjoint_left.1 hsLd h (Finset.mem_union_right _ haf')
    · exact Finset.disjoint_left.1 hI.gFree h haf'
    · exact Finset.disjoint_left.1 hBfd h haf
    · rw [hgiv.1] at h
      exact Finset.disjoint_left.1 hscd (hgsc h) (Finset.mem_union_right _ haf')
  have hmc := move_cases hl hmv
  obtain ⟨R, hR, hR'⟩ := bj_env_split hI.prodOk hprod
  have hσpt : σ₁.pool = σ.pool ∧ σ₁.tok = σ.tok := by
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -⟩ <;> exact ⟨rfl, rfl⟩
  have hσdom : σ₁.lk.dom ∪ σ₁.th.dom ⊆ σ.lk.dom ∪ σ.th.dom ∪ B := by
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, rfl, hact⟩
    · exact Finset.subset_union_left
    · refine (hact.tblStep.dom_sub).trans ?_
      exact Finset.union_subset_union (subset_refl _) hmade
  obtain ⟨hσlk, hσth, hσpl, hσtk, -⟩ := cfg_dom_sub hσD
  obtain ⟨hclk, hcth, hcpl, hctk, -⟩ := cfg_dom_sub hsc
  have hscw : Disjoint sc y.wait := hscd.mono_right Finset.subset_union_left
  have hscf : Disjoint sc y.env.free := hscd.mono_right Finset.subset_union_right
  have hgn : l.given ⊆ l.names := MvLbl.given_subset_names l
  obtain ⟨hlib1, -⟩ := hN.made sf y.env B N l₀ acc e1 hGsf hsfx hm
  rw [hgiv.1] at hlib1
  have hlib1d : Disjoint (sf ∪ B ∪ l.given) y.wait :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hsfw, hBw⟩,
      hlw.mono_left hgn⟩
  have hlib1s : sf ∪ B ∪ l.given ⊆ y.seen ∪ B ∪ l.names :=
    Finset.union_subset_union (Finset.union_subset_union hsfseen (subset_refl _)) hgn
  have hseenE : Supports (↑(y.seen ∪ B ∪ l.names) : Set 𝔸) e1 :=
    hlib1.mono (Finset.coe_subset.2 hlib1s)
  have hgL : tkn ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part e1) ⊆
      tkn ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) ∪ l.names := by
    rcases hmc with ⟨-, rfl, rfl, -⟩ | ⟨lb, T', -, rfl, rfl, -⟩
    · have e : ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part e1).2 =
          ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2 := hok
      show tkn _ ⊆ tkn _ ∪ (∅ : Finset 𝔸)
      rw [Finset.union_empty]
      unfold tkn
      rw [e]
    · obtain ⟨T₀, T₀', hact⟩ := hok
      exact hact.tkn_sub
  have hTS : tkn pr1 ⊆ tkn y.prod ∪ l.names := by
    rw [tkn_join hR', tkn_join hR]
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with ha | ha
    · have := hgL ha
      simp only [Finset.mem_union] at this
      tauto
    · tauto
  have hgT : tkn g ⊆ tkn y.prod := by
    have : tkn g = tkn y.shown := by unfold tkn; rw [hg]
    rw [this]; exact tkn_shown_sub y
  have hprodD : tkn y.prod ⊆ D := tkn_subset_of_supports hyPr
  have hprivSub : e1.priv ⊆ y.env.priv ∪ B ∪ y.env.free := by
    rcases hpriv with h | ⟨-, h⟩
    · rw [h]; exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact h
  have hdisjPriv : ∀ A : Finset 𝔸, Disjoint A y.env.priv → A ⊆ D → A ⊆ sc →
      Disjoint A e1.priv := fun A h1 h2 h3 => Finset.disjoint_left.2 fun a ha ha' => by
    have h := hprivSub ha'
    simp only [Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact Finset.disjoint_left.1 h1 ha h
    · exact Finset.disjoint_left.1 hBD h (h2 ha)
    · exact Finset.disjoint_left.1 hscf (h3 ha) h
  have hprodPriv : Disjoint (tkn y.prod) (gh.Pc ∪ e1.priv) := by
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    rcases Finset.mem_union.1 ha' with h | h
    · exact Finset.disjoint_left.1 hI.tsEnv ha (Finset.mem_union_left _ h)
    · have h' := hprivSub h
      simp only [Finset.mem_union] at h'
      rcases h' with (h' | h') | h'
      · exact Finset.disjoint_left.1 hI.tsEnv ha (Finset.mem_union_right _ h')
      · exact Finset.disjoint_left.1 hBD h' (hprodD ha)
      · exact Finset.disjoint_left.1 hI.tkFree ha h'
  have hnodePriv : ∀ lb : SSA.Pool.Lbl 𝔸 W Fml, l₀ = .node lb → e1.priv = y.env.priv := fun lb h => by
    rcases hpriv with hp | ⟨hq, -⟩
    · exact hp
    · rw [h] at hq; cases hq
  obtain ⟨dk, hdk⟩ := park_apart hI.parkRest hI.prodOk
  have hparkCell : ∀ ℓ ∈ y.park.2.2.1.dom,
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2.2.1.val ℓ = none := fun ℓ hℓ => by
    obtain ⟨R', hR'⟩ := hI.parkLk ℓ hℓ
    have := cells_at hdk ℓ
    rw [hR'] at this
    exact ojoin_full_none this
  have hparkHdl : ∀ a ∈ y.park.2.1.dom,
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2.1.val a = none := fun a ha =>
    ojoin_excl_none (hdls_at hdk a) (FMap.mem_dom_iff.1 ha |>.elim fun _ h => by simp [h])
  have hparkRun : ∀ a ∈ y.park.2.2.2.dom,
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2.2.2.val a = none := fun a ha =>
    ojoin_excl_none (runs_at hdk a) (FMap.mem_dom_iff.1 ha |>.elim fun _ h => by simp [h])
  have hcopy : ∀ ℓ R' r, y.pool.lk.val ℓ = some (R', .free r) → ℓ ∉ y.priv → ∀ p₀ cl,
      cl.held = true → Join p₀ (cell W ℓ cl) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) →
      False := fun ℓ R' r h1 h2 p₀ cl hh hj => by
    obtain ⟨cl', hcl', hnh⟩ := hI.cpFree ℓ R' r h1 h2
    have hgl : ohd (((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2.2.1.val ℓ) = true := by
      rw [(ojoin_hd (cells_at hj ℓ)).1]; simp [cell, ohd, hh]
    have e1' := (ojoin_hd (cells_at hR ℓ)).1
    rw [hcl', hgl, Bool.true_or] at e1'
    simp [ohd, hnh] at e1'
  have hentPc : ∀ lb : SSA.Pool.Lbl 𝔸 W Fml, l₀ = .node lb → lb.made = ∅ → (Lbl.ent lb) ∉ gh.Pc :=
    fun lb h hm0 hP => by
      rw [h] at hok
      obtain ⟨T₀, T₀', hact⟩ := hok
      have := tkn_left hR (hact.entTok.mem hm0)
      exact Finset.disjoint_left.1 hI.tsEnv this (Finset.mem_union_left _ hP)
  have htkNH : ∀ (lb : SSA.Pool.Lbl 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), EAct sem σ.toTbl g lb T' g₁ →
      ∀ ℓ, ohd (g.2.2.1.val ℓ) = true → ohd ((Lbl.takes lb).2.2.1.val ℓ) = false := by
    intro lb T' hact ℓ hgℓ
    have hts := hact.tblStep
    have key : ∀ (i : Slot 𝔸) (r : Part 𝔸 W Fml), i ∈ σ.slots → i ≠ Slot.env →
        σ.part g i = r → ohd (r.2.2.1.val ℓ) = false := by
      intro i r hi hie hr
      obtain ⟨c, -, hc, -⟩ := bj_pair hfit.prod Cfg.env_mem_slots hi (Ne.symm hie)
      rw [hr] at hc
      have := ojoin_hd (cells_at hc ℓ)
      cases h : ohd (r.2.2.1.val ℓ)
      · rfl
      · exact (this.2 ⟨hgℓ, h⟩).elim
    cases lb with
    | join a pq =>
      obtain ⟨Q, hQ, -⟩ := hts
      exact key (.ent a) pq (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hQ)) (by simp)
        (by simp [Cfg.part, hQ, ThrE.part])
    | acquire ℓ' r =>
      obtain ⟨R', hR', -⟩ := hts
      exact key (.lock ℓ') r (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hR')) (by simp)
        (by simp [Cfg.part, hR', LockE.part])
    | destroy ℓ' r =>
      obtain ⟨R', hR', -⟩ := hts
      exact key (.lock ℓ') r (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hR')) (by simp)
        (by simp [Cfg.part, hR', LockE.part])
    | fork => rfl
    | stop => rfl
    | detach => rfl
    | newlock => rfl
    | release => rfl
  have hsubE : ∀ r : Part 𝔸 W Fml, Sub r g → Disjoint (tkn r) (gh.Pc ∪ y.env.priv) :=
    fun r ⟨x, hx⟩ => hI.tsEnv.mono_left ((tkn_right hx).trans hgT)
  have hpcPriv : ∀ A : Finset 𝔸, Disjoint A (gh.Pc ∪ y.env.priv) → A ⊆ D → A ⊆ sc →
      Disjoint A (gh.Pc ∪ e1.priv) := fun A h1 h2 h3 =>
    Finset.disjoint_union_right.2 ⟨h1.mono_right Finset.subset_union_left,
      hdisjPriv A (h1.mono_right Finset.subset_union_right) h2 h3⟩
  refine
    { prodOk := ?prodOk, libProd := ?libProd, libFix := ?libFix, libThr := ?libThr, ownWait := ?ownWait,
      tkWait := ?tkWait, privWait := ?privWait, seenG := ?seenG, seenD := ?seenD, seenPool := ?seenPool,
      seenProd := ?seenProd, seenEnv := ?seenEnv, seenWait := ?seenWait, seenPriv := ?seenPriv,
      conf := ?conf, libConf := ?libConf, noOwn := ?noOwn, parkHeap := ?parkHeap, cpLk := ?cpLk,
      cpFree := ?cpFree, deadLk := ?deadLk, cpTh := ?cpTh, deadTh := ?deadTh, deadThr := ?deadThr,
      privApart := ?privApart, libPrivApart := ?libPrivApart, pcFree := ?pcFree, pcD := ?pcD,
      pcApart := ?pcApart, tokOut := ?tokOut, tsLkOut := ?tsLkOut, tsThOut := ?tsThOut, tsOld := ?tsOld,
      tsEnv := ?tsEnv, privThr := ?privThr, parkRest := ?parkRest, parkLk := ?parkLk,
      parkPriv := ?parkPriv, bdWait := ?bdWait, tsLkOld := ?tsLkOld, tsThOld := ?tsThOld,
      shWait := ?shWait, cpRun := ?cpRun, deadRun := ?deadRun, tkFree := ?tkFree, gFree := ?gFree,
      restThr := ?restThr, libTok := ?libTok, libPrivThr := ?libPrivThr, libOld := ?libOld }
  case prodOk => exact hprod
  case libProd => exact hlib
  case libFix =>
    exact ⟨sf ∪ B ∪ l.given, hGsf.trans (Finset.subset_union_left.trans Finset.subset_union_left),
      hlib1, hlib1s, hlib1d⟩
  case libThr =>
    rw [hσpt.1]
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    have h := hthr ha
    simp only [Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact Finset.disjoint_left.1 hI.libThr h ha'
    · exact Finset.disjoint_left.1 hBD h (hσpl ha')
    · exact Finset.disjoint_left.1 hscf (hcpl ha') h
  case ownWait => exact hI.ownWait
  case tkWait =>
    exact Finset.disjoint_left.2 fun a ha haw => by
      rcases Finset.mem_union.1 (hTS ha) with h | h
      · exact Finset.disjoint_left.1 hI.tkWait h haw
      · exact Finset.disjoint_left.1 hlw h haw
  case privWait => exact hI.privWait
  case seenG => exact hI.seenG.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  case seenD =>
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (h | h) | h
    · exact Or.inl (Or.inl (hI.seenD h))
    · exact Or.inl (Or.inr (hBN h))
    · rcases Finset.mem_union.1 (hnamesD h) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (hBN h))
  case seenPool =>
    exact hI.seenPool.mono (Finset.coe_subset.2
      (Finset.subset_union_left.trans Finset.subset_union_left))
  case seenProd =>
    have h1 : Supports (↑(y.seen ∪ B ∪ l.names) : Set 𝔸) y.pool :=
      hI.seenPool.mono (Finset.coe_subset.2
        (Finset.subset_union_left.trans Finset.subset_union_left))
    exact Cfg.supports_prod h1 (lib_part_supports hseenE) hprod
  case seenEnv => exact hseenE
  case seenWait =>
    exact hI.seenWait.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  case seenPriv =>
    exact hI.seenPriv.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  case conf =>
    refine ⟨sc ∪ l.names, hmv.supports (hsc.mono (Finset.coe_subset.2 Finset.subset_union_left))
      Finset.subset_union_right, ?_⟩
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hscw, hscf.mono_right hfree⟩,
      Finset.disjoint_union_right.2 ⟨hlw, hnFree⟩⟩
  case libConf =>
    rw [hgiv.1] at hsp1 hse1
    refine ⟨sL ∪ G ∪ Bf ∪ l.given, hsp1, hse1, ?_⟩
    have hGw : Disjoint G y.wait := hsfw.mono_left hGsf
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hsLd.mono_right (Finset.union_subset_union (subset_refl _) hfree),
        Finset.disjoint_union_right.2 ⟨hGw, hI.gFree.mono_right hfree⟩⟩,
      Finset.disjoint_union_right.2 ⟨?_, hBfd⟩⟩,
      Finset.disjoint_union_right.2 ⟨hscw.mono_left hgsc, (hscf.mono_left hgsc).mono_right hfree⟩⟩
    exact (Finset.disjoint_union_left.2 ⟨hBw, hfreeW⟩).mono_left hBf
  case noOwn =>
    refine Finset.disjoint_left.2 fun a ha haw => ?_
    rcases Finset.mem_union.1 (H.ownJoin _ _ _ hR'.1 ha) with h | h
    · have h1 := H.ownSupp _ h
      have h2 := supp_fst_subset_part (lib_part_supports hlib1) h1
      exact Finset.disjoint_left.1 hlib1d h2 haw
    · exact Finset.disjoint_left.1 hI.noOwn (H.ownSub _ _ _ (join_comm hR.1) h) haw
  case parkHeap => exact hI.parkHeap
  case deadThr => rw [hσpt.1]; exact hI.deadThr
  case privApart =>
    refine (Finset.disjoint_left.2 fun a ha ha' => ?_)
    rcases Finset.mem_union.1 (hσdom ha') with h | h
    · exact Finset.disjoint_left.1 hI.privApart ha h
    · exact Finset.disjoint_left.1 hBD h (hyPv ha)
  case libPrivApart =>
    rcases hpriv with hp | ⟨hq, hp⟩
    · rw [hp]
      refine (Finset.disjoint_left.2 fun a ha ha' => ?_)
      rcases Finset.mem_union.1 (hσdom ha') with h | h
      · exact Finset.disjoint_left.1 hI.libPrivApart ha h
      · exact Finset.disjoint_left.1 hBD h (hoPv ha)
    · have hσe : σ₁ = σ := by
        rcases hmc with ⟨h, -⟩ | ⟨lb, T', -, -, h, -⟩
        · exact h
        · rw [hq] at h; cases h
      rw [hσe]
      refine (Finset.disjoint_left.2 fun a ha ha' => ?_)
      have h := hp ha
      simp only [Finset.mem_union] at h ha'
      rcases h with (h | h) | h
      · exact Finset.disjoint_left.1 hI.libPrivApart h (by simp only [Finset.mem_union]; exact ha')
      · rcases ha' with h' | h'
        · exact Finset.disjoint_left.1 hBD h (hσlk h')
        · exact Finset.disjoint_left.1 hBD h (hσth h')
      · rcases ha' with h' | h'
        · exact Finset.disjoint_left.1 hscf (hclk h') h
        · exact Finset.disjoint_left.1 hscf (hcth h') h
  case pcFree => exact hI.pcFree.mono_right (Finset.union_subset_union (subset_refl _) hfree)
  case pcD => exact hI.pcD.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  case pcApart =>
    have hPB : Disjoint gh.Pc B := (hBD.mono_right hI.pcD).symm
    have hPF : Disjoint gh.Pc y.env.free := hI.pcFree.mono_right Finset.subset_union_right
    have h0 := hI.pcApart
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    have h0a := Finset.disjoint_left.1 h0 ha
    simp only [Finset.mem_union, not_or] at h0a ha'
    rcases ha' with ((((h | h) | h) | h) | h) | h
    · exact h0a.1.1.1.1.1 h
    · exact h0a.1.1.1.1.2 h
    · exact h0a.1.1.1.2 h
    · have := htbl (Finset.mem_union_left _ h)
      simp only [Finset.mem_union] at this
      rcases this with ((h | h) | h) | h
      · exact h0a.1.1.2 h
      · exact h0a.1.2 h
      · exact Finset.disjoint_left.1 hPB ha h
      · exact Finset.disjoint_left.1 hPF ha h
    · have := htbl (Finset.mem_union_right _ h)
      simp only [Finset.mem_union] at this
      rcases this with ((h | h) | h) | h
      · exact h0a.1.1.2 h
      · exact h0a.1.2 h
      · exact Finset.disjoint_left.1 hPB ha h
      · exact Finset.disjoint_left.1 hPF ha h
    · rcases hpriv with hp | ⟨-, hp⟩
      · rw [hp] at h; exact h0a.2 h
      · have := hp h
        simp only [Finset.mem_union] at this
        rcases this with (h | h) | h
        · exact h0a.2 h
        · exact Finset.disjoint_left.1 hPB ha h
        · exact Finset.disjoint_left.1 hPF ha h
  case tokOut => rw [hσpt.2]; exact hI.tokOut
  case tsOld =>
    rw [hσpt.1]
    intro s c p hs
    rcases hpriv with hp | ⟨-, hp⟩
    · rw [hp]; exact hI.tsOld s c p hs
    · refine Finset.disjoint_left.2 fun a ha ha' => ?_
      have h := hp ha'
      simp only [Finset.mem_union] at h
      rcases h with (h | h) | h
      · exact Finset.disjoint_left.1 (hI.tsOld s c p hs) ha h
      · exact Finset.disjoint_left.1 hBD h ((Cfg.supports_thr hσD hs).2.2 (tkn_sub_supp p ha))
      · exact Finset.disjoint_left.1 hscf ((Cfg.supports_thr hsc hs).2.2 (tkn_sub_supp p ha)) h
  case privThr => rw [hσpt.1]; exact hI.privThr
  case parkRest => exact hI.parkRest
  case parkLk => exact hI.parkLk
  case parkPriv => exact hI.parkPriv
  case bdWait => exact hI.bdWait
  case shWait =>
    show Disjoint (supp (𝔸 := 𝔸) (LzSt.shown ⟨y.pool, pr1, e1, y.wait, y.priv, y.bound,
      y.seen ∪ B ∪ l.names, y.park⟩).2) y.wait
    rw [← hg₁]
    have hsg : supp (𝔸 := 𝔸) g₁.2 ⊆ supp g.2 ∪ l.names := by
      rcases hmc with ⟨-, rfl, -, h⟩ | ⟨lb, T', -, rfl, -, hact⟩
      · rw [h]; exact Finset.subset_union_left
      · exact hact.supp_sub
    rw [hg] at hsg
    exact Finset.disjoint_left.2 fun a ha haw => by
      rcases Finset.mem_union.1 (hsg ha) with h | h
      · exact Finset.disjoint_left.1 hI.shWait h haw
      · exact Finset.disjoint_left.1 hlw h haw
  case cpRun => exact hI.cpRun
  case deadRun => exact hI.deadRun
  case tkFree =>
    exact Finset.disjoint_left.2 fun a ha haf => by
      rcases Finset.mem_union.1 (hTS ha) with h | h
      · exact Finset.disjoint_left.1 hI.tkFree h (hfree haf)
      · exact Finset.disjoint_left.1 hnFree h haf
  case gFree => exact hI.gFree.mono_right hfree
  case restThr => rw [hσpt.1]; exact hI.restThr
  case libTok =>
    rw [hσpt.2]
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    have h := hids ha'
    simp only [Finset.mem_union] at h
    rcases h with ((h | h) | h) | h
    · exact Finset.disjoint_left.1 hI.libTok ha (Finset.mem_union_left _ h)
    · exact Finset.disjoint_left.1 hI.libTok ha (Finset.mem_union_right _ h)
    · exact Finset.disjoint_left.1 hBD h (hσtk ha)
    · exact Finset.disjoint_left.1 hscf (hctk ha) h
  case cpLk =>
    intro ℓ R' r h1 h2
    have h0 := hI.cpLk ℓ R' r h1 h2
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact h0
    · show T'.lk.val ℓ = _
      have hts := hact.tblStep
      by_cases hn : (Lbl.IsLk lb) → ℓ ≠ (Lbl.ent lb)
      · rw [hts.lk_eq hn]; exact h0
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        rw [hl0] at hok
        obtain ⟨T₀, T₀', hact0⟩ := hok
        cases lb with
        | newlock a R₁ r₁ => exact absurd (h0.symm.trans hts.1) (by simp)
        | acquire a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | destroy a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | release a r₁ =>
          obtain ⟨p₀, cl, hh, hj⟩ := hact0.entTok
          exact (hcopy a R' r h1 h2 p₀ cl hh hj).elim
        | fork => exact hlk.elim
        | stop => exact hlk.elim
        | join => exact hlk.elim
        | detach => exact hlk.elim
  case deadLk =>
    intro ℓ hℓ
    obtain ⟨h1, R', h0⟩ := hI.deadLk ℓ hℓ
    refine ⟨h1, R', ?_⟩
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact h0
    · show T'.lk.val ℓ = _
      have hts := hact.tblStep
      by_cases hn : (Lbl.IsLk lb) → ℓ ≠ (Lbl.ent lb)
      · rw [hts.lk_eq hn]; exact h0
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        rw [hl0] at hok
        obtain ⟨T₀, T₀', hact0⟩ := hok
        cases lb with
        | newlock a R₁ r₁ => exact absurd (h0.symm.trans hts.1) (by simp)
        | acquire a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | destroy a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | release a r₁ =>
          obtain ⟨p₀, cl, hh, hj⟩ := hact0.entTok
          exact absurd (hparkCell a hℓ) (ojoin_ne_none_r (cells_at hj a) (by simp [cell]))
        | fork => exact hlk.elim
        | stop => exact hlk.elim
        | join => exact hlk.elim
        | detach => exact hlk.elim
  case cpTh =>
    intro a ha hap
    obtain ⟨h1, h2, Q, p, h3, h4⟩ := hI.cpTh a ha hap
    refine ⟨hσpt.1 ▸ h1, h2, Q, p, h3, ?_⟩
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact h4
    · show T'.th.val a = none ∨ T'.th.val a = some (Q, .running)
      have hts := hact.tblStep
      by_cases hn : ¬ (Lbl.IsLk lb) → a ≠ (Lbl.ent lb)
      · rw [hts.th_eq hn]; exact h4
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        have hok' := hok
        rw [hl0] at hok'
        obtain ⟨T₀, T₀', hact0⟩ := hok'
        cases lb with
        | fork b Q₁ =>
          have hb : b ∈ B := hmade (by rw [hl0]; exact Finset.mem_singleton_self _)
          exact (Finset.disjoint_left.1 hBD hb ((cfg_dom_sub hyP).2.1 ha)).elim
        | stop b pq =>
          rcases hts with ⟨Q₁, -, -, -⟩ | ⟨-, rfl⟩
          · obtain ⟨g₀, Q₂, hj⟩ := hact0.entTok
            exact absurd (hparkRun b (hI.cpRun b ha hap))
              (ojoin_ne_none_r (runs_at hj b) (by simp [runTok]))
          · exact h4
        | join b pq =>
          obtain ⟨Q₁, hQ, -⟩ := hts
          rcases h4 with h | h
          · exact absurd (h.symm.trans hQ) (by simp)
          · have := h.symm.trans hQ; simp at this
        | detach b =>
          obtain ⟨Q₁, e, -, -, rfl⟩ := hts
          left; simp [Tbl.thDel, Lbl.ent]
        | newlock => exact (hlk trivial).elim
        | acquire => exact (hlk trivial).elim
        | release => exact (hlk trivial).elim
        | destroy => exact (hlk trivial).elim
  case deadTh =>
    intro a ha
    obtain ⟨h1, Q, h0⟩ := hI.deadTh a ha
    refine ⟨h1, ?_⟩
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact ⟨Q, h0⟩
    · show ∃ Q, T'.th.val a = some (Q, .running)
      have hts := hact.tblStep
      by_cases hn : ¬ (Lbl.IsLk lb) → a ≠ (Lbl.ent lb)
      · rw [hts.th_eq hn]; exact ⟨Q, h0⟩
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        have hok' := hok
        rw [hl0] at hok'
        obtain ⟨T₀, T₀', hact0⟩ := hok'
        cases lb with
        | fork b Q₁ => exact absurd (h0.symm.trans hts.1) (by simp)
        | stop b pq =>
          rcases hts with ⟨Q₁, -, -, -⟩ | ⟨-, rfl⟩
          · obtain ⟨g₀, Q₂, hj⟩ := hact0.entTok
            exact absurd (hparkRun b (hI.deadRun b ha))
              (ojoin_ne_none_r (runs_at hj b) (by simp [runTok]))
          · exact ⟨Q, h0⟩
        | join b pq =>
          obtain ⟨Q₁, hQ, -⟩ := hts
          have := h0.symm.trans hQ; simp at this
        | detach b =>
          obtain ⟨p₀, Q₂, hj⟩ := hact0.entTok
          exact absurd (hparkHdl b ha) (ojoin_ne_none_r (hdls_at hj b) (by simp [hdl]))
        | newlock => exact (hlk trivial).elim
        | acquire => exact (hlk trivial).elim
        | release => exact (hlk trivial).elim
        | destroy => exact (hlk trivial).elim
  case libOld => exact hOld
  case libPrivThr =>
    rw [hσpt.1]
    exact (hdisjPriv _ (hI.libPrivThr.symm) (cfg_dom_sub hσD).2.2.1
      (cfg_dom_sub hsc).2.2.1).symm
  case tsLkOld =>
    intro ℓ R' e he
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact hdisjPriv _ (hI.tsLkOld ℓ R' e he) ((tkn_sub_supp _).trans (supp_lk_part hσD he))
        ((tkn_sub_supp _).trans (supp_lk_part hsc he))
    · rw [hnodePriv lb hl0]
      change T'.lk.val ℓ = _ at he
      have hts := hact.tblStep
      by_cases hn : (Lbl.IsLk lb) → ℓ ≠ (Lbl.ent lb)
      · rw [hts.lk_eq hn] at he; exact hI.tsLkOld ℓ R' e he
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        cases lb with
        | newlock a R₁ r₁ =>
          obtain ⟨-, rfl, hsub, -⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact (hsubE r₁ hsub).mono_right Finset.subset_union_right
        | acquire a r₁ =>
          obtain ⟨R₁, -, rfl⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          simp [LockE.part, tkn_eq_tk, tk_emp]
        | release a r₁ =>
          obtain ⟨R₁, -, rfl, hsub⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          exact (hsubE r₁ hsub).mono_right Finset.subset_union_right
        | destroy a r₁ =>
          obtain ⟨R₁, -, rfl⟩ := hts
          simp [Tbl.lkDel, Lbl.ent] at he
        | fork => exact hlk.elim
        | stop => exact hlk.elim
        | join => exact hlk.elim
        | detach => exact hlk.elim
  case tsLkOut =>
    intro ℓ hℓ R' e he
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · have h := hI.tsLkOut ℓ hℓ R' e he
      exact ⟨hpcPriv _ h.1 ((tkn_sub_supp _).trans (supp_lk_part hσD he))
        ((tkn_sub_supp _).trans (supp_lk_part hsc he)), h.2⟩
    · rw [hnodePriv lb hl0]
      change T'.lk.val ℓ = _ at he
      have hts := hact.tblStep
      by_cases hn : (Lbl.IsLk lb) → ℓ ≠ (Lbl.ent lb)
      · rw [hts.lk_eq hn] at he; exact hI.tsLkOut ℓ hℓ R' e he
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        cases lb with
        | newlock a R₁ r₁ =>
          obtain ⟨-, rfl, hsub, hr₁⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hsubE r₁ hsub, fun p hp => ?_⟩
          have e' : tkn p = tkn r₁ := H.tokSame _ p r₁ hp hr₁
          rw [e']
          exact (hsubE r₁ hsub).mono_right Finset.subset_union_left
        | acquire a r₁ =>
          obtain ⟨R₁, hR₁, rfl⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨by simp [LockE.part, tkn_eq_tk, tk_emp], (hI.tsLkOut _ hℓ _ _ hR₁).2⟩
        | release a r₁ =>
          obtain ⟨R₁, hR₁, rfl, hsub⟩ := hts
          simp only [Tbl.lkIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨hsubE r₁ hsub, (hI.tsLkOut _ hℓ _ _ hR₁).2⟩
        | destroy a r₁ =>
          obtain ⟨R₁, -, rfl⟩ := hts
          simp [Tbl.lkDel, Lbl.ent] at he
        | fork => exact hlk.elim
        | stop => exact hlk.elim
        | join => exact hlk.elim
        | detach => exact hlk.elim
  case tsThOld =>
    intro a Q e he
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact hdisjPriv _ (hI.tsThOld a Q e he) ((tkn_sub_supp _).trans (supp_th_part hσD he))
        ((tkn_sub_supp _).trans (supp_th_part hsc he))
    · rw [hnodePriv lb hl0]
      change T'.th.val a = _ at he
      have hts := hact.tblStep
      by_cases hn : ¬ (Lbl.IsLk lb) → a ≠ (Lbl.ent lb)
      · rw [hts.th_eq hn] at he; exact hI.tsThOld a Q e he
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        cases lb with
        | fork b Q₁ =>
          obtain ⟨-, rfl⟩ := hts
          simp only [Tbl.thIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          simp [ThrE.part, tkn_eq_tk, tk_emp]
        | stop b pq =>
          rcases hts with ⟨Q₁, -, rfl, hsub⟩ | ⟨-, rfl⟩
          · simp only [Tbl.thIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
              Prod.mk.injEq] at he
            obtain ⟨-, rfl⟩ := he
            exact (hsubE pq hsub).mono_right Finset.subset_union_right
          · exact hI.tsThOld _ Q e he
        | join b pq =>
          obtain ⟨Q₁, -, rfl⟩ := hts
          simp [Tbl.thDel, Lbl.ent] at he
        | detach b =>
          obtain ⟨Q₁, e₁, -, -, rfl⟩ := hts
          simp [Tbl.thDel, Lbl.ent] at he
        | newlock => exact (hlk trivial).elim
        | acquire => exact (hlk trivial).elim
        | release => exact (hlk trivial).elim
        | destroy => exact (hlk trivial).elim
  case tsThOut =>
    intro a ha Q e he
    rcases hmc with ⟨rfl, -⟩ | ⟨lb, T', rfl, -, hl0, hact⟩
    · exact hpcPriv _ (hI.tsThOut a ha Q e he) ((tkn_sub_supp _).trans (supp_th_part hσD he))
        ((tkn_sub_supp _).trans (supp_th_part hsc he))
    · rw [hnodePriv lb hl0]
      change T'.th.val a = _ at he
      have hts := hact.tblStep
      by_cases hn : ¬ (Lbl.IsLk lb) → a ≠ (Lbl.ent lb)
      · rw [hts.th_eq hn] at he; exact hI.tsThOut a ha Q e he
      · simp only [not_imp, ne_eq, not_not] at hn
        obtain ⟨hlk, rfl⟩ := hn
        cases lb with
        | fork b Q₁ =>
          obtain ⟨-, rfl⟩ := hts
          simp only [Tbl.thIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
            Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          simp [ThrE.part, tkn_eq_tk, tk_emp]
        | stop b pq =>
          rcases hts with ⟨Q₁, -, rfl, hsub⟩ | ⟨-, rfl⟩
          · simp only [Tbl.thIns, Lbl.ent, FMap.val_insert_self, Option.some.injEq,
              Prod.mk.injEq] at he
            obtain ⟨-, rfl⟩ := he
            exact hsubE pq hsub
          · exact hI.tsThOut _ ha Q e he
        | join b pq =>
          obtain ⟨Q₁, -, rfl⟩ := hts
          simp [Tbl.thDel, Lbl.ent] at he
        | detach b =>
          obtain ⟨Q₁, e₁, -, -, rfl⟩ := hts
          simp [Tbl.thDel, Lbl.ent] at he
        | newlock => exact (hlk trivial).elim
        | acquire => exact (hlk trivial).elim
        | release => exact (hlk trivial).elim
        | destroy => exact (hlk trivial).elim
  case tsEnv =>
    rw [tkn_join hR']
    refine Finset.disjoint_union_left.2 ⟨?_, hprodPriv.mono_left (tkn_right hR)⟩
    rcases hmc with ⟨-, rfl, rfl, -⟩ | ⟨lb, T', -, rfl, rfl, hact⟩
    · have e : tkn ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part e1) =
          tkn ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) := by
        have h : ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part e1).2 =
            ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2 := hok
        unfold tkn; rw [h]
      rw [e]; exact hprodPriv.mono_left (tkn_left hR)
    · rw [hnodePriv lb rfl]
      have hok' := hok
      obtain ⟨T₀, T₀', hact0⟩ := hok'
      have hts := hact.tblStep
      refine Finset.disjoint_left.2 fun a ha ha' => ?_
      have h := hact0.tkn_sub' ha
      simp only [Finset.mem_union] at h
      rcases h with (h | h) | h
      · exact Finset.disjoint_left.1 hI.tsEnv (tkn_left hR h) ha'
      · have hb : a ∈ B := hmade h
        rcases Finset.mem_union.1 ha' with h' | h'
        · exact Finset.disjoint_left.1 hBD hb (hI.pcD h')
        · exact Finset.disjoint_left.1 hBD hb (hoPv h')
      · cases lb with
        | acquire b r =>
          obtain ⟨R₁, hR₁, -⟩ := hts
          have hb := hentPc (.acquire b r) rfl rfl
          exact Finset.disjoint_left.1 (hI.tsLkOut b hb R₁ _ hR₁).1 h ha'
        | destroy b r =>
          obtain ⟨R₁, hR₁, -⟩ := hts
          have hb := hentPc (.destroy b r) rfl rfl
          exact Finset.disjoint_left.1 (hI.tsLkOut b hb R₁ _ hR₁).1 h ha'
        | join b pq =>
          obtain ⟨Q₁, hQ₁, -⟩ := hts
          have hb := hentPc (.join b pq) rfl rfl
          exact Finset.disjoint_left.1 (hI.tsThOut b hb Q₁ _ hQ₁) h ha'
        | fork => simp [Lbl.takes, tkn_eq_tk, tk_emp] at h
        | stop => simp [Lbl.takes, tkn_eq_tk, tk_emp] at h
        | detach => simp [Lbl.takes, tkn_eq_tk, tk_emp] at h
        | newlock => simp [Lbl.takes, tkn_eq_tk, tk_emp] at h
        | release => simp [Lbl.takes, tkn_eq_tk, tk_emp] at h
  case cpFree =>
    intro ℓ R' r h1 h2
    obtain ⟨cl0, hcl0, hnh0⟩ := hI.cpFree ℓ R' r h1 h2
    have hRgl := cells_at hR ℓ
    rw [hcl0] at hRgl
    have hR1 := cells_at hR' ℓ
    have hd0 := (ojoin_hd hRgl).1
    have hd0' : (ohd (((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2.2.1.val ℓ) ||
        ohd (R.2.2.1.val ℓ)) = false := by rw [← hd0]; simp [ohd, hnh0]
    rw [Bool.or_eq_false_iff] at hd0'
    obtain ⟨hglF, hRF⟩ := hd0'
    have hshown1 : g₁.2.2.1.val ℓ = (pr1.2.2.1.val ℓ).map fun c => c.setHeld true := by
      rw [show g₁.2.2.1.val ℓ = _ from congrArg (fun t : Tok 𝔸 Fml => t.2.1.val ℓ) hg₁]
      refine LzSt.shown_cell _ ?_ ?_
      · exact FMap.mem_dom_of_eq_some h1
      · exact h2
    have hgℓ : g.2.2.1.val ℓ = some (cl0.setHeld true) := by
      rw [show g.2.2.1.val ℓ = _ from congrArg (fun t : Tok 𝔸 Fml => t.2.1.val ℓ) hg]
      rw [LzSt.shown_cell y (FMap.mem_dom_of_eq_some h1) h2, hcl0]
      rfl
    suffices hsuf : pr1.2.2.1.val ℓ ≠ none ∧ ohd (pr1.2.2.1.val ℓ) = false by
      obtain ⟨hne, hhd⟩ := hsuf
      cases hc : pr1.2.2.1.val ℓ with
      | none => exact absurd hc hne
      | some c => exact ⟨c, rfl, by rw [hc] at hhd; exact hhd⟩
    rcases hmc with ⟨-, rfl, rfl, -⟩ | ⟨lb, T', rfl, rfl, rfl, hact⟩
    · have h : ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part e1).2 =
          ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2 := hok
      have e : ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part e1).2.2.1.val ℓ =
          ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2.2.1.val ℓ := by rw [h]
      rw [e] at hR1
      rw [OJoin.func hR1 hRgl]
      exact ⟨by simp, by simp [ohd, hnh0]⟩
    · have hn : (Lbl.IsLk lb) → ℓ ≠ (Lbl.ent lb) := by
        intro hlk he
        subst he
        have h0 := hI.cpLk _ R' r h1 h2
        have hts := hact.tblStep
        have hok' := hok
        obtain ⟨T₀, T₀', hact0⟩ := hok'
        cases lb with
        | newlock a R₁ r₁ => exact absurd (h0.symm.trans hts.1) (by simp)
        | acquire a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | destroy a r₁ =>
          obtain ⟨R₁, h, -⟩ := hts
          have := h0.symm.trans h
          simp at this
        | release a r₁ =>
          obtain ⟨p₀, cl, hh, hj⟩ := hact0.entTok
          exact hcopy a R' r h1 h2 p₀ cl hh hj
        | fork => exact hlk.elim
        | stop => exact hlk.elim
        | join => exact hlk.elim
        | detach => exact hlk.elim
      obtain ⟨T₀, T₀', hact0⟩ := hok
      obtain ⟨c, gv, hc1, hc2, hgv⟩ := hact0.cells ℓ hn
      obtain ⟨cg, gvg, hg1, hg2, hgvg⟩ := hact.cells ℓ hn
      have htk := htkNH lb T' hact ℓ (by rw [hgℓ]; rfl)
      have hcg := (ojoin_hd hc1).1
      rw [hglF] at hcg
      have hcF : ohd c = false := by
        cases h : ohd c
        · rfl
        · rw [h, Bool.true_or] at hcg; exact absurd hcg (by simp)
      have hgvF : ohd gv = false := by
        rw [hcF, Bool.false_or] at hcg; exact hcg.symm
      have hgl'F : ohd (((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part e1).2.2.1.val ℓ) = false := by
        rw [(ojoin_hd hc2).1, hcF, htk]; rfl
      refine ⟨?_, by rw [(ojoin_hd hR1).1, hgl'F, hRF]; rfl⟩
      rcases hgv with rfl | hgv
      · have hcgl : ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env).2.2.1.val ℓ = c :=
          OJoin.none_right_iff.1 hc1
        by_cases hgn : c = none
        · rw [hcgl, hgn] at hRgl
          have hRs : R.2.2.1.val ℓ = some cl0 := (OJoin.none_left_iff.1 hRgl).symm
          exact ojoin_ne_none_r hR1 (by rw [hRs]; simp)
        · exact ojoin_ne_none hR1 (ojoin_ne_none hc2 hgn)
      · have hgvgF : ohd gvg = false := by
          rcases hgvg with rfl | hgvg
          · rfl
          · rw [hgvg, ← hgv]; exact hgvF
        have hcgT : ohd cg = true := by
          have := (ojoin_hd hg1).1
          rw [hgℓ, hgvgF, Bool.or_false] at this
          exact this.symm
        have hcgne : cg ≠ none := by
          intro h; rw [h] at hcgT; simp [ohd] at hcgT
        have hg1ne := ojoin_ne_none hg2 hcgne
        intro hp
        rw [hshown1, hp] at hg1ne
        exact hg1ne rfl

theorem proof_backInv_env_thr (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀) (hlb : LbThr M sem E y.env B N l₀ x₁.env)
    (_hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀ ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park) :
    BackInvRestAt M sem E own G gh D σ g z y B N l σ₁ g₁
      x₁ := by
  obtain ⟨hlib, hfree, hpriv, hthr, hids, htbl, hsup, hmade, hold⟩ := hlb.facts H
  exact backInv_env_core H hl (acc := false) (Or.inl ⟨hlb, fun h => by cases h⟩) hok hprod hkeep
    hlib hfree hpriv hthr hids htbl hsup hmade hold

theorem proof_backInv_env_E (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hl : LRel NoRes l l₀)
    (hE : BsEnv sem E (y.env.pool, y.env.prod, y.env.env) B N l₀ acc
      (x₁.env.pool, x₁.env.prod, x₁.env.env))
    (hfp : x₁.env.free = y.env.free ∧ x₁.env.priv = y.env.priv)
    (_hnew : ∀ l', l₀ = .node l' → Disjoint l'.new (y.pool.pool.dom ∪ y.pool.out.dom))
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) l₀ ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env))
    (hprod : BigJoin (y.pool.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env)) y.pool.slots x₁.prod)
    (hkeep : x₁.pool = y.pool ∧ x₁.wait = y.wait ∧ x₁.priv = y.priv ∧ x₁.bound = y.bound ∧
      x₁.seen = y.seen ∪ B ∪ l.names ∧ x₁.park = y.park) :
    BackInvRestAt M sem E own G gh D σ g z y B N l σ₁ g₁
      x₁ := by
  intro hI hσD hyD hfit hlw hlw' hmv hfits hB hout hout₁ hg hg₁
  obtain ⟨-, -, hyE, -, -, -, -, -⟩ := LzSt.supports_iff.1 hyD
  obtain ⟨-, -, -, hoF, -⟩ := LibSt.supports_iff.1 hyE
  have hBfree : Disjoint B y.env.free :=
    (Finset.disjoint_union_right.1 hB).1.mono_right hoF
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hE.facts H (V := y.env.free) hBfree
  exact backInv_env_core H hl (Or.inr ⟨hE, hfp.1, hfp.2⟩) hok hprod hkeep f1 (by rw [hfp.1])
    (Or.inl hfp.2) f2 f3 f4 (by rw [hfp.1]; exact f5) (hE.fresh H.named)
    (by rw [hfp.2]; exact f6 _) hI hσD hyD hfit hlw hlw' hmv hfits hB hout hout₁ hg hg₁

end

end SSA.V292a0645.SC.Pool

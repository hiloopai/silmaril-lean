module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongComm.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongComm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

section General

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z : Type u} [Nominal 𝔸 Z]

theorem proof_only_persAct_of {𝒜 : S.Act → Prop} {a : S.Act} (ha : 𝒜 a) (h : M.PersAct a) :
    (M.only 𝒜).PersAct a where
  safe h0 hj := by
    rw [only_step_of ha] at h0 ⊢
    exact h.safe h0 hj
  frame h0 hj hO := by
    rw [only_step_of ha] at h0 hO
    exact h.frame h0 hj hO
  move h0 hj hO hmem hsub hda hdw hj' hj₂ hj₂' hd := by
    rw [only_step_of ha] at h0 hO
    obtain ⟨O₂, h1, h2⟩ := h.move h0 hj hO hmem hsub hda hdw hj' hj₂ hj₂' hd
    exact ⟨O₂, (only_step_of ha _).trans h1, h2⟩

variable {a b : S.Act} {f : S.R a → S.R b → Z}

theorem CommAt.proof_parts (hI : M.NoInvent) (hPb : M.PersAct b) {h : W}
    (h0 : M.step b h ≠ none) {D : Finset 𝔸} {g w w₁ w₂ : W} {B B' : Finset 𝔸} {x : S.R a}
    {y : S.R b} (hc : M.CommAt a b D w) (hj : Join h g w)
    (hs : M.Step (Tree.op a) w B (Tree.ret x) w₁)
    (hs' : M.Step (Tree.op b) w₁ B' (Tree.ret y) w₂) (hb : supp b ⊆ D)
    (hBD : Disjoint B D) (hB'D : Disjoint B' (D ∪ B ∪ supp x ∪ supp w)) :
    ∃ v h_b, M.Step (Tree.op b) w B' (Tree.ret y) v ∧ Join h_b g v ∧
      M.Step (Tree.op a) v B (Tree.ret x) w₂ ∧ Disjoint B (supp y) := by
  obtain ⟨Oa, x', hsa, hmem, hsub, hda, hdw, hx⟩ := step_op_iff.1 hs
  obtain rfl := Tree.ret_inj hx
  obtain ⟨Ob, y', hsb, hmem', hsub', hdb, hdw', hy⟩ := step_op_iff.1 hs'
  obtain rfl := Tree.ret_inj hy
  have hB'w : Disjoint B' (supp w) := hB'D.mono_right Finset.subset_union_right
  obtain ⟨v, Ob', Oa', hb', hy', ha', hx', hBy, hsubx, hsuby⟩ :=
    hc B x w₁ B' y w₂ Oa Ob hsa hmem hsub
      (Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨hBD, hdw⟩, hda⟩) hsb hmem'
      hsub' (Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨hB'D, hdw'⟩, hdb⟩)
  have hsb' : M.Step (Tree.op b) w B' (Tree.ret y) v :=
    step_op_iff.2 ⟨Ob', y, hb', hy', hsuby, hdb, hB'w, rfl⟩
  obtain ⟨h_b, hjb⟩ := hPb.frame h0 hj hb' hy' hsuby hdb hB'w
  have hv : supp v ⊆ supp b ∪ supp w ∪ B' :=
    (hsb'.supports hI (Tree.supports_op (supp_supports b))).2
  have hBB' : Disjoint B B' :=
    (hB'D.mono_right (Finset.subset_union_right.trans (Finset.subset_union_left.trans
      Finset.subset_union_left))).symm
  refine ⟨v, h_b, hsb', hjb, step_op_iff.2 ⟨Oa', x, ha', hx', hsubx, hda, ?_, rfl⟩, hBy⟩
  refine Disjoint.mono_right hv ?_
  exact Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
    ⟨hBD.mono_right hb, hdw⟩, hBB'⟩

variable {E : Env 𝔸 W}

theorem AShow.proof_both (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y))
    {D N : Finset 𝔸} {h h₁ h₂ w w₁ w₂ : W} {q q₁ : E.Q} {B B' : Finset 𝔸} {x : S.R a}
    {y : S.R b} (m : E.Moves h D q N q₁) (hj : Join h (E.frame q₁) w)
    (hs : M.Step (Tree.op a) w B (Tree.ret x) w₁) (hj₁ : Join h₁ (E.frame q₁) w₁)
    (hs' : M.Step (Tree.op b) w₁ B' (Tree.ret y) w₂) (hj₂ : Join h₂ (E.frame q₁) w₂)
    (hB : Disjoint B (D ∪ N)) (hB' : Disjoint B' (D ∪ N ∪ B)) (hBb : Disjoint B (supp b))
    (hB'x : Disjoint B' (supp x)) {ob : AOb 𝔸 W E.Q Z}
    (hs₂ : M.AShow E (D ∪ N ∪ B ∪ B') (Tree.ret (f x y) : Tree S.R Z) h₂ q₁ ob) :
    M.AShow E D (two a b f) h q (ob.pre (B ∪ B') N) := by
  have hk : FunSupports (↑(supp (𝔸 := 𝔸) x) : Set 𝔸)
      (fun y : S.R b => (Tree.ret (f x y) : Tree S.R Z)) := fun π hπ y => by
    rw [Tree.smul_ret, hf, smul_eq_of_fixes_supp hπ]
  have s₁ := AShow.op_bind hk (Env.Moves.refl (D ∪ N ∪ B) q₁) hj₁ hs' hj₂
    (by rwa [Finset.union_empty]) hB'x (ob := ob) (by rw [Finset.union_empty]; exact hs₂)
  have s₂ := AShow.op_bind (funSupports_two_inner (a := a) hf) m hj hs hj₁ hB hBb s₁
  rw [AOb.pre_pre, Finset.union_empty] at s₂
  exact s₂

theorem AShow.proof_of_two {D : Finset 𝔸} {h : W} {q : E.Q} {ob : AOb 𝔸 W E.Q Z}
    (hs : M.AShow E D (two a b f) h q ob) :
    E.Idle h D q ob ∨ ∃ N₀ q₀ w₀ w₀' B₁ x h₁, E.Moves h D q N₀ q₀ ∧ Join h (E.frame q₀) w₀ ∧
      M.Step (Tree.op a) w₀ B₁ (Tree.ret x) w₀' ∧ Join h₁ (E.frame q₀) w₀' ∧
      Disjoint B₁ (D ∪ N₀) ∧
      (E.Idle h₁ (D ∪ N₀ ∪ B₁) q₀ ob ∨
        ∃ N₁ q₁ w₁ w₁' B₂ y h₂ ob₂, E.Moves h₁ (D ∪ N₀ ∪ B₁) q₀ N₁ q₁ ∧
          Join h₁ (E.frame q₁) w₁ ∧ M.Step (Tree.op b) w₁ B₂ (Tree.ret y) w₁' ∧
          Join h₂ (E.frame q₁) w₁' ∧ Disjoint B₂ (D ∪ N₀ ∪ B₁ ∪ N₁) ∧
          M.AShow E (D ∪ N₀ ∪ B₁ ∪ N₁ ∪ B₂) (Tree.ret (f x y) : Tree S.R Z) h₂ q₁ ob₂ ∧
          ob = ob₂.pre (B₁ ∪ B₂) (N₀ ∪ N₁)) := by
  rcases AShow.of_op_bind (a := a)
    (k := fun x => Tree.bind (Tree.op b) fun y => Tree.ret (f x y)) hs with
    hid | ⟨N₀, q₀, w₀, w₀', B₁, x, h₁, ob₁, m₀, hj₀, hs₀, hj₀', hB₁, hs₁, rfl⟩
  · exact Or.inl hid
  · refine Or.inr ⟨N₀, q₀, w₀, w₀', B₁, x, h₁, m₀, hj₀, hs₀, hj₀', hB₁, ?_⟩
    rcases hs₁.of_op_bind with
      hid | ⟨N₁, q₁, w₁, w₁', B₂, y, h₂, ob₂, m₁, hj₁, hs₁', hj₁', hB₂, hs₂, rfl⟩
    · rw [hid.pre]
      exact Or.inl hid
    · exact Or.inr ⟨N₁, q₁, w₁, w₁', B₂, y, h₂, ob₂, m₁, hj₁, hs₁', hj₁', hB₂, hs₂,
        AOb.pre_pre _ _ _ _ _⟩

theorem proof_refNom_two_delay (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {s : Finset 𝔸} {h : W}
    (hsa : supp a ⊆ s) (hsb : supp b ⊆ s) (hh : supp h ⊆ s) (hPa : M.PersAct a)
    (hPb : M.PersAct b) (h0a : M.step a h ≠ none) (h0b : M.step b h ≠ none)
    (hcomm : ∀ g w, Join h g w → M.CommAt a b s w)
    (hroom : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' →
      Join h' g w' → ∀ g', (∃ w₁, Join h' g' w₁) → ∃ w₁, Join h g' w₁) :
    M.RefNom s (two a b f) (two b a fun y x => f x y) h := by
  have hf' : ∀ (π : FinPerm 𝔸) (y : S.R b) (x : S.R a), π • f x y = f (π • x) (π • y) :=
    fun π y x => hf π x y
  -- the two steps, taken in the frame of the second, in the other order
  have key : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → ∀ {N₀ N₁ : Finset 𝔸} {q₀ q₁ : E.Q}
      {w₀ w₀' h₁ w₁ w₁' : W} {B₁ B₂ : Finset 𝔸} {x : S.R a} {y : S.R b},
      E.Moves h D q N₀ q₀ → Join h (E.frame q₀) w₀ → M.Step (Tree.op a) w₀ B₁ (Tree.ret x) w₀' →
      Join h₁ (E.frame q₀) w₀' → Disjoint B₁ (D ∪ N₀) → E.Moves h₁ (D ∪ N₀ ∪ B₁) q₀ N₁ q₁ →
      Join h₁ (E.frame q₁) w₁ → M.Step (Tree.op b) w₁ B₂ (Tree.ret y) w₁' →
      Disjoint B₂ (D ∪ N₀ ∪ B₁ ∪ N₁) →
      ∃ w v h_b, E.Moves h D q (N₀ ∪ N₁) q₁ ∧ Join h (E.frame q₁) w ∧
        M.Step (Tree.op b) w B₂ (Tree.ret y) v ∧ Join h_b (E.frame q₁) v ∧
        M.Step (Tree.op a) v B₁ (Tree.ret x) w₁' ∧ Disjoint B₁ (supp y) := by
    intro E _ D q hsD hN hq N₀ N₁ q₀ q₁ w₀ w₀' h₁ w₁ w₁' B₁ B₂ x y m₀ hj₀ hs₀ hj₀' hB₁ m₁ hj₁
      hs₁ hB₂
    have hr := hroom _ _ _ _ _ _ hj₀ hs₀ hj₀'
    have kn : AKnown E D (Tree.op a : Tree S.R (S.R a)) h q :=
      ⟨hN, (Tree.supports_op (supp_supports a)).mono (Finset.coe_subset.2 (hsa.trans hsD)),
        hh.trans hsD, hq⟩
    have hd₁ := m₁.disjoint
    have m₁' : E.Moves h (D ∪ N₀) q₀ N₁ q₁ :=
      (m₁.part hr (hd₁.mono_right ((hh.trans hsD).trans
        (Finset.subset_union_left.trans Finset.subset_union_left)))).change
        (hd₁.mono_right Finset.subset_union_left)
    obtain ⟨w, hj⟩ := hr _ ⟨_, hj₁⟩
    have k₀ := m₀.known kn
    have k₁ := m₁'.known k₀
    have hg : supp (E.frame q₁) ⊆ D ∪ N₀ ∪ N₁ := k₁.env.supp_frame k₁.state
    have hB₁N : Disjoint B₁ (D ∪ N₀ ∪ N₁) := Finset.disjoint_union_right.2
      ⟨hB₁, (hd₁.mono_right Finset.subset_union_right).symm⟩
    have hs₀' : M.Step (Tree.op a) w B₁ (Tree.ret x) w₁ :=
      hPa.step_move hW h0a hj₀ hs₀ hj₀' hj hj₁ (hB₁N.mono_right hg)
    have hx : supp x ⊆ D ∪ N₀ ∪ B₁ := (k₀.step hI hW hj₀ hs₀ hj₀').supp_ret
    have hw : supp w ⊆ D ∪ N₀ ∪ N₁ := by
      rw [hW _ _ _ hj]
      exact Finset.union_subset k₁.part hg
    obtain ⟨v, h_b, hsb', hjb, hsa', hBy⟩ := (hcomm _ w hj).proof_parts hI hPb h0b hj hs₀' hs₁ hsb
      (hB₁.mono_right (hsD.trans Finset.subset_union_left)) (hB₂.mono_right (by fin_names))
    exact ⟨w, v, h_b, m₀.trans m₁', hj, hsb', hjb, hsa', hBy⟩
  refine refNom_of_show fun E _ D q hsD hN hq _ ob hs => ?_
  rcases AShow.proof_of_two hs with hid | ⟨N₀, q₀, w₀, w₀', B₁, x, h₁, m₀, hj₀, hs₀, hj₀', hB₁,
    hid | ⟨N₁, q₁, w₁, w₁', B₂, y, h₂, ob₂, m₁, hj₁, hs₁, hj₁', hB₂, hs₂, rfl⟩⟩
  · exact ⟨ob, hid.show _, rfl⟩
  · -- the environment goes on beside the part after `a`, hence beside `h`
    have hid' : E.Idle h (D ∪ N₀ ∪ B₁) q₀ ob :=
      hid.part (hroom _ _ _ _ _ _ hj₀ hs₀ hj₀') (by fin_names)
    exact ⟨ob, (m₀.idle (hid'.anti Finset.subset_union_left)).show _, rfl⟩
  · obtain ⟨w, v, h_b, m, hj, hsb', hjb, hsa', hBy⟩ :=
      key E D q hsD hN hq m₀ hj₀ hs₀ hj₀' hB₁ m₁ hj₁ hs₁ hB₂
    have hm₁ := m₁.disjoint
    have e : D ∪ (N₀ ∪ N₁) ∪ B₂ ∪ B₁ = D ∪ N₀ ∪ B₁ ∪ N₁ ∪ B₂ := by grind
    exact ⟨_, AShow.proof_both hf' m hj hsb' hjb hsa' hj₁' (by fin_names) (by fin_names) (by fin_names)
      hBy (by rw [e]; exact hs₂), congrArg AOb.out (AOb.pre_congr (Finset.union_comm _ _) rfl _)⟩

theorem proof_two_advance_key (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {s : Finset 𝔸} {h : W}
    (hsa : supp a ⊆ s) (hsb : supp b ⊆ s) (hh : supp h ⊆ s) (hPb : M.PersAct b)
    (h0b : M.step b h ≠ none) (hcomm : ∀ g w, Join h g w → M.CommAt a b s w)
    (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (hsD : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) {N₀ : Finset 𝔸} {q₀ : E.Q}
    {w₀ w₀' h₁ w h₂ : W} {B₁ B₂ : Finset 𝔸} {x : S.R a} {y : S.R b}
    (m₀ : E.Moves h D q N₀ q₀) (hj₀ : Join h (E.frame q₀) w₀)
    (hs₀ : M.Step (Tree.op a) w₀ B₁ (Tree.ret x) w₀') (hj₀' : Join h₁ (E.frame q₀) w₀')
    (hB₁ : Disjoint B₁ (D ∪ N₀)) (hs₁ : M.Step (Tree.op b) w₀' B₂ (Tree.ret y) w)
    (hj₁ : Join h₂ (E.frame q₀) w) (hB₂ : Disjoint B₂ (D ∪ N₀ ∪ B₁)) :
    supp h₂ ⊆ D ∪ N₀ ∪ B₁ ∪ B₂ ∧ ∃ v h_b, M.Step (Tree.op b) w₀ B₂ (Tree.ret y) v ∧
      Join h_b (E.frame q₀) v ∧ M.Step (Tree.op a) v B₁ (Tree.ret x) w ∧
      Disjoint B₁ (supp y) := by
  have kn : AKnown E D (Tree.op a : Tree S.R (S.R a)) h q :=
    ⟨hN, (Tree.supports_op (supp_supports a)).mono (Finset.coe_subset.2 (hsa.trans hsD)),
      hh.trans hsD, hq⟩
  have k₀ := m₀.known kn
  have kx := k₀.step hI hW hj₀ hs₀ hj₀'
  have hx : supp x ⊆ D ∪ N₀ ∪ B₁ := kx.supp_ret
  have hw₀ : supp w₀ ⊆ D ∪ N₀ := by
    rw [hW _ _ _ hj₀]
    exact Finset.union_subset k₀.part (k₀.env.supp_frame k₀.state)
  have kb : AKnown E (D ∪ N₀ ∪ B₁) (Tree.op b : Tree S.R (S.R b)) h₁ q₀ :=
    ⟨kx.env, (Tree.supports_op (supp_supports b)).mono (Finset.coe_subset.2
      (hsb.trans (hsD.trans (Finset.subset_union_left.trans Finset.subset_union_left)))),
      kx.part, kx.state⟩
  refine ⟨(kb.step hI hW hj₀' hs₁ hj₁).part, ?_⟩
  exact (hcomm _ w₀ hj₀).proof_parts hI hPb h0b hj₀ hs₀ hs₁ hsb
    (hB₁.mono_right (hsD.trans Finset.subset_union_left)) (hB₂.mono_right (by fin_names))

theorem proof_refNom_two_advance (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {s : Finset 𝔸} {h : W}
    (hsa : supp a ⊆ s) (hsb : supp b ⊆ s) (hh : supp h ⊆ s) (hPb : M.PersAct b)
    (h0b : M.step b h ≠ none) (hcomm : ∀ g w, Join h g w → M.CommAt a b s w)
    (hnext : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' →
      Join h' g w' → M.step b h' ≠ none ∧ (∃ O, M.step b w' = some O ∧ O.Nonempty) ∧
        ∀ g₁ w₁ B' y w₁' h'', Join h' g₁ w₁ → M.Step (Tree.op b) w₁ B' (Tree.ret y) w₁' →
          Join h'' g₁ w₁' → ∀ g', Disjoint B' (supp g') → (∃ w₂, Join h' g' w₂) →
            ∃ w₂, Join h'' g' w₂) :
    M.RefNom s (two a b f) (two b a fun y x => f x y) h := by
  have hf' : ∀ (π : FinPerm 𝔸) (y : S.R b) (x : S.R a), π • f x y = f (π • x) (π • y) :=
    fun π y x => hf π x y
  refine refNom_of_show fun E _ D q hsD hN hq _ ob hs => ?_
  have kn : AKnown E D (Tree.op a : Tree S.R (S.R a)) h q :=
    ⟨hN, (Tree.supports_op (supp_supports a)).mono (Finset.coe_subset.2 (hsa.trans hsD)),
      hh.trans hsD, hq⟩
  rcases AShow.proof_of_two hs with hid | ⟨N₀, q₀, w₀, w₀', B₁, x, h₁, m₀, hj₀, hs₀, hj₀', hB₁,
    hid | ⟨N₁, q₁, w₁, w₁', B₂, y, h₂, ob₂, m₁, hj₁, hs₁, hj₁', hB₂, hs₂, rfl⟩⟩
  · exact ⟨ob, hid.show _, rfl⟩
  · -- `b` is done where `a` was, and the environment goes on beside the part after it
    obtain ⟨h0b', ⟨O, hO, o, ho⟩, hr⟩ := hnext _ _ _ _ _ _ hj₀ hs₀ hj₀'
    have k₀ := m₀.known kn
    have kx := k₀.step hI hW hj₀ hs₀ hj₀'
    obtain ⟨A, hA⟩ := hid.fresh hE hI hW kx.env kx.part kx.state
    obtain ⟨B₀, ⟨y, w⟩, rfl, hd₀⟩ :=
      Res.exists_rep_disjoint o (supp b ∪ supp w₀' ∪ (D ∪ N₀ ∪ B₁) ∪ A)
    rw [← Res.mk_inter_supp] at ho
    have hB₂ : Disjoint (B₀ ∩ supp (𝔸 := 𝔸) (y, w))
        (supp b ∪ supp w₀' ∪ (D ∪ N₀ ∪ B₁) ∪ A) := hd₀.mono_left Finset.inter_subset_left
    have hdb : Disjoint (B₀ ∩ supp (𝔸 := 𝔸) (y, w)) (supp b) := by fin_names
    have hdw : Disjoint (B₀ ∩ supp (𝔸 := 𝔸) (y, w)) (supp w₀') := by fin_names
    have hs₁ : M.Step (Tree.op b) w₀' (B₀ ∩ supp (𝔸 := 𝔸) (y, w)) (Tree.ret y) w :=
      step_op_iff.2 ⟨O, y, hO, ho, Finset.inter_subset_right, hdb, hdw, rfl⟩
    obtain ⟨h₂, hj⟩ := hPb.frame h0b' hj₀' hO ho Finset.inter_subset_right hdb hdw
    have hr₂ := hr _ _ _ _ _ _ hj₀' hs₁ hj
    obtain ⟨hh₂, v, h_b, hsb', hjb, hsa', hBy⟩ :=
      proof_two_advance_key hI hW hsa hsb hh hPb h0b hcomm E D q hsD hN hq m₀ hj₀ hs₀ hj₀' hB₁ hs₁ hj
        (by fin_names)
    have hid₂ : E.Idle h₂ (D ∪ N₀ ∪ B₁ ∪ B₀ ∩ supp (𝔸 := 𝔸) (y, w)) q₀ ob :=
      hA _ h₂ (by fin_names) (by fin_names) hr₂ hh₂
    have e : D ∪ N₀ ∪ B₀ ∩ supp (𝔸 := 𝔸) (y, w) ∪ B₁ =
        D ∪ N₀ ∪ B₁ ∪ B₀ ∩ supp (𝔸 := 𝔸) (y, w) := by grind
    refine ⟨_, AShow.proof_both hf' m₀ hj₀ hsb' hjb hsa' hj (by fin_names) (by fin_names)
      (by fin_names) hBy (by rw [e]; exact hid₂.show _), ?_⟩
    rw [hid.pre]
  · obtain ⟨h0b', -, hr⟩ := hnext _ _ _ _ _ _ hj₀ hs₀ hj₀'
    have hr₂ := hr _ _ _ _ _ _ hj₁ hs₁ hj₁'
    have k₀ := m₀.known kn
    have hg : supp (E.frame q₀) ⊆ D ∪ N₀ := k₀.env.supp_frame k₀.state
    have hd₁ := m₁.disjoint
    obtain ⟨w, hj⟩ := hr₂ _ (by fin_names) ⟨_, hj₀'⟩
    -- the step of `b`, in the frame of the step of `a`
    have hs₁' : M.Step (Tree.op b) w₀' B₂ (Tree.ret y) w :=
      hPb.step_move hW h0b' hj₁ hs₁ hj₁' hj₀' hj (hB₂.mono_right (by fin_names))
    obtain ⟨hh₂, v, h_b, hsb', hjb, hsa', hBy⟩ :=
      proof_two_advance_key hI hW hsa hsb hh hPb h0b hcomm E D q hsD hN hq m₀ hj₀ hs₀ hj₀' hB₁ hs₁' hj
        (hB₂.mono_right (by fin_names))
    have m₁' : E.Moves h₂ (D ∪ N₀ ∪ B₂ ∪ B₁) q₀ N₁ q₁ :=
      (m₁.part_apart hr₂ k₀.env k₀.state (by fin_names)
        (Finset.disjoint_left.2 fun n hn hn' => by
          have := hh₂ hn'
          fin_names)).change (by fin_names)
    have e : D ∪ N₀ ∪ B₂ ∪ B₁ ∪ N₁ = D ∪ N₀ ∪ B₁ ∪ N₁ ∪ B₂ := by grind
    refine ⟨_, AShow.proof_both hf' m₀ hj₀ hsb' hjb hsa' hj (by fin_names) (by fin_names)
      (by fin_names) hBy (m₁'.show (by rw [e]; exact hs₂)), ?_⟩
    rw [AOb.pre_pre]
    exact congrArg AOb.out (AOb.pre_congr (by grind) rfl _)

end General

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

theorem proof_withGhostT_persAct_new (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhostT El).PersAct (newA 𝔸 S₀ El W) :=
  proof_only_persAct_of (M := M₀.withGhost El) (𝒜 := TStep 𝔸 S₀ El W) trivial (localAct_new hW1).persAct

theorem proof_withGhostT_persAct_inhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) :
    (M₀.withGhostT El).PersAct (inhA S₀ s 𝓟) :=
  proof_only_persAct_of (M := M₀.withGhost El) (𝒜 := TStep 𝔸 S₀ El W) trivial (persAct_inhale hW1 𝓟)

theorem proof_withGhostT_persAct_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) : (M₀.withGhostT El).PersAct (exhA S₀ s 𝓟) :=
  proof_only_persAct_of (M := M₀.withGhost El) (𝒜 := TStep 𝔸 S₀ El W) hd
    (localAct_exhale hW1 hd).persAct

theorem proof_withGhostT_persAct_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hf : 𝓟.Functional) : (M₀.withGhostT El).PersAct (obsA S₀ s 𝓟) :=
  proof_only_persAct_of (M := M₀.withGhost El) (𝒜 := TStep 𝔸 S₀ El W) hf
    (localAct_observe hW1 hf).persAct

theorem proof_withGhostT_persAct_act {a : S₀.Act} (ha : M₀.LocalAct a) :
    (M₀.withGhostT El).PersAct (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inl a.kind) a.arg) :=
  proof_only_persAct_of (M := M₀.withGhost El) (𝒜 := TStep 𝔸 S₀ El W) trivial
    (localAct_base ha).persAct

theorem proof_inhale_step_part (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    {h g w w' h' : W} {B : Finset 𝔸} {x : El s} (hj : Join h g w)
    (hs : (M₀.withGhostT El).Step (Tree.op (inhA S₀ s 𝓟)) w B (Tree.ret x) w')
    (hj' : Join h' g w') : ∃ p, p ∈ 𝓟.sat x ∧ Join h p h' ∧ B = supp (𝔸 := 𝔸) (x, p) \ supp 𝓟 := by
  obtain ⟨O, b, hstep, hmem, hsub, hda, hdw, hx⟩ := step_op_iff.1 hs
  obtain rfl := Tree.ret_inj hx
  rw [withGhostT_step_inhale] at hstep
  obtain rfl := Option.some.inj hstep
  rw [ActSig.supp_act] at hda
  obtain ⟨p, hp, hjp, hB⟩ := inhaleSet_mk (A := El s) hW1 hmem hsub
    (Finset.disjoint_union_right.2 ⟨hdw, hda⟩)
  exact ⟨p, hp, join_part_of_add hj hjp hj', hB⟩

theorem proof_exhale_step_part (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) {h g w w' h' : W} {B : Finset 𝔸} {x : El s} (hj : Join h g w)
    (hs : (M₀.withGhostT El).Step (Tree.op (exhA S₀ s 𝓟)) w B (Tree.ret x) w')
    (hj' : Join h' g w') : ∃ p, p ∈ 𝓟.sat x ∧ Join h' p h ∧ B = ∅ := by
  obtain ⟨O, b, hstep, hmem, hsub, -, -, hx⟩ := step_op_iff.1 hs
  obtain rfl := Tree.ret_inj hx
  rw [withGhostT_step_exhale hd] at hstep
  obtain rfl := orFault_eq_some hstep
  obtain ⟨p, hp, hjp, hB⟩ := exhaleSet_mk (A := El s) hW1 hd hmem hsub
  exact ⟨p, hp, join_part_of_add hj' hjp hj, hB⟩

theorem proof_new_step_part {h g w w' h' : W} {B : Finset 𝔸} {x : 𝔸} (hj : Join h g w)
    (hs : (M₀.withGhostT El).Step (Tree.op (newA 𝔸 S₀ El W)) w B (Tree.ret x) w')
    (hj' : Join h' g w') : h' = h := by
  obtain ⟨O, b, hstep, hmem, hsub, -, hdw, hx⟩ := step_op_iff.1 hs
  obtain rfl := Tree.ret_inj hx
  rw [withGhostT_step_new] at hstep
  obtain rfl := Option.some.inj hstep
  obtain ⟨hww, -, -⟩ := newSet_mk (𝔸 := 𝔸) hmem hsub hdw
  rw [hww] at hj'
  exact join_cancel hj' hj

theorem proof_commAt_inhale_inhale (hW1 : NomSepAlg.W1 𝔸 W) {s t : Srt} (𝓟 : Fam 𝔸 (El s) W)
    (𝓠 : Fam 𝔸 (El t) W) {n : Finset 𝔸} (hP : supp 𝓟 ⊆ n) (hQ : supp 𝓠 ⊆ n) (w : W) :
    (M₀.withGhostT El).CommAt (inhA S₀ s 𝓟) (inhA S₀ t 𝓠) n w := by
  intro B (x : El s) w' B' (y : El t) w₂ Oa Ob ha hx hsub hd hb hy hsub' hd'
  rw [withGhostT_step_inhale] at ha hb
  obtain rfl := Option.some.inj ha
  obtain rfl := Option.some.inj hb
  simp only [Finset.disjoint_union_right] at hd hd'
  obtain ⟨wq, m1, m2, hBy, h1, h2⟩ := inhaleSet_comm (A := El s) (A' := El t) hW1 hx hsub hd.1.2
    (hd.1.1.mono_right hP) (hd.1.1.mono_right hQ) hy hsub' hd'.1.2
    (hd'.1.1.1.1.1.mono_right hQ) hd'.1.1.1.1.2 hd'.1.1.2
  exact ⟨wq, _, _, withGhostT_step_inhale 𝓠 w, m1, withGhostT_step_inhale 𝓟 wq, m2, hBy, h1, h2⟩

theorem proof_commAt_exhale_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s t : Srt} {𝓟 : Fam 𝔸 (El s) W}
    {𝓠 : Fam 𝔸 (El t) W} (hdP : 𝓟.Determinate) (hdQ : 𝓠.Determinate) (n : Finset 𝔸) (w : W) :
    (M₀.withGhostT El).CommAt (exhA S₀ s 𝓟) (exhA S₀ t 𝓠) n w := by
  intro B (x : El s) w' B' (y : El t) w₂ Oa Ob ha hx hsub hd hb hy hsub' hd'
  rw [withGhostT_step_exhale hdP] at ha
  rw [withGhostT_step_exhale hdQ] at hb
  obtain rfl := orFault_eq_some ha
  obtain rfl := orFault_eq_some hb
  obtain ⟨v, e1, e2, rfl, rfl⟩ :=
    exhaleSet_comm (A := El s) (A' := El t) hW1 hdP hdQ hx hsub hy hsub'
  refine ⟨v, {Res.mk ∅ (y, v)}, {Res.mk ∅ (x, w₂)}, ?_, Set.mem_singleton _, ?_,
    Set.mem_singleton _, Finset.disjoint_empty_left _, Finset.empty_subset _,
    Finset.empty_subset _⟩
  · rw [withGhostT_step_exhale hdQ, e1, orFault_singleton]
    rfl
  · rw [withGhostT_step_exhale hdP, e2, orFault_singleton]
    rfl

theorem proof_commAt_new_left (hN : (M₀.withGhostT El).NoInvent) (b : (ghostSig 𝔸 S₀ El W).Act)
    {n : Finset 𝔸} (hb : supp b ⊆ n) (w : W) :
    (M₀.withGhostT El).CommAt (newA 𝔸 S₀ El W) b n w := by
  intro B (x : 𝔸) w' B' y w₂ Oa Ob ha hx hsub hd hb' hy hsub' hd'
  rw [withGhostT_step_new] at ha
  obtain rfl := Option.some.inj ha
  simp only [Finset.disjoint_union_right] at hd hd'
  obtain ⟨hww, hBx, hxw⟩ := newSet_mk (𝔸 := 𝔸) hx hsub hd.1.2
  subst hBx
  rw [hww] at hb'
  have hxb : x ∉ supp b := fun h => Finset.disjoint_singleton_left.1 hd.1.1 (hb h)
  have hxB' : x ∉ B' := fun h =>
    Finset.disjoint_left.1 hd'.1.1.1.1.2 h (Finset.mem_singleton_self x)
  have hxy : x ∉ supp (𝔸 := 𝔸) (y, w₂) := fun hx' => by
    have h1 : x ∈ supp (𝔸 := 𝔸) (Res.mk B' (y, w₂)) := by
      rw [Res.supp_mk, Finset.mem_sdiff]
      exact ⟨hx', hxB'⟩
    have h2 := (hN b w Ob hb' _ hy) h1
    rw [Finset.mem_union] at h2
    tauto
  have hxy1 : x ∉ supp (𝔸 := 𝔸) y := fun h => hxy (by
    rw [supp_prod]
    exact Finset.mem_union_left _ h)
  have hxy2 : x ∉ supp (𝔸 := 𝔸) w₂ := fun h => hxy (by
    rw [supp_prod]
    exact Finset.mem_union_right _ h)
  have m : Res.mk {x} (x, w₂) ∈ newSet (𝔸 := 𝔸) w₂ := ⟨x, hxy2, rfl⟩
  refine ⟨w₂, Ob, newSet w₂, hb', hy, withGhostT_step_new w₂, m,
    Finset.disjoint_singleton_left.2 hxy1, singleton_subset_supp_pair x w₂, hsub'⟩

theorem proof_commAt_new_right (b : (ghostSig 𝔸 S₀ El W).Act) (n : Finset 𝔸) (w : W) :
    (M₀.withGhostT El).CommAt b (newA 𝔸 S₀ El W) n w := by
  intro B y v B' (x : 𝔸) w₂ Ob Oa hb' hy hsub hd ha hx hsub' hd'
  rw [withGhostT_step_new] at ha
  obtain rfl := Option.some.inj ha
  simp only [Finset.disjoint_union_right] at hd hd'
  obtain ⟨hww, hBx, -⟩ := newSet_mk (𝔸 := 𝔸) hx hsub' hd'.1.2
  subst hBx
  subst hww
  have hxw : x ∉ supp w := Finset.disjoint_singleton_left.1 hd'.1.1.2
  have m : Res.mk {x} (x, w) ∈ newSet (𝔸 := 𝔸) w := ⟨x, hxw, rfl⟩
  exact ⟨w, newSet w, Ob, withGhostT_step_new w, m, hb', hy,
    disjoint_supp_name hd'.1.1.1.1.2, hsub, singleton_subset_supp_pair x w⟩

section Laws

variable {Z : Type u} [Nominal 𝔸 Z]

theorem proof_refNom_inhale_inhale (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {s t : Srt}
    (𝓟 : Fam 𝔸 (El s) W) (𝓠 : Fam 𝔸 (El t) W)
    {f : El s → El t → Z} (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y))
    {n : Finset 𝔸} {h : W} (hP : supp 𝓟 ⊆ n) (hQ : supp 𝓠 ⊆ n) (hh : supp h ⊆ n) :
    (M₀.withGhostT El).RefNom n (two (inhA S₀ s 𝓟) (inhA S₀ t 𝓠) f)
      (two (inhA S₀ t 𝓠) (inhA S₀ s 𝓟) fun y x => f x y) h := by
  refine proof_refNom_two_delay (a := inhA S₀ s 𝓟) (b := inhA S₀ t 𝓠) (f := f)
    (withGhostT_noInvent hI hW1) hW1 hf ?_ ?_ hh
    (proof_withGhostT_persAct_inhale hW1 𝓟) (proof_withGhostT_persAct_inhale hW1 𝓠) ?_ ?_
    (fun g w _ => proof_commAt_inhale_inhale hW1 𝓟 𝓠 hP hQ w) ?_
  · rw [ActSig.supp_act]
    exact hP
  · rw [ActSig.supp_act]
    exact hQ
  · rw [withGhostT_step_inhale]
    exact Option.some_ne_none _
  · rw [withGhostT_step_inhale]
    exact Option.some_ne_none _
  · intro g w B x w' h' hj hs hj'
    obtain ⟨p, -, hjp, -⟩ := proof_inhale_step_part hW1 hj hs hj'
    exact room_of_join hjp

variable (hE : M₀.Equivariant) (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem proof_refNom_exhale_exhale {s t : Srt} {𝓟 : Fam 𝔸 (El s) W} {𝓠 : Fam 𝔸 (El t) W}
    (hdP : 𝓟.Determinate) (hdQ : 𝓠.Determinate) {f : El s → El t → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {n : Finset 𝔸}
    {h p q r qr : W} {e : El s} {e' : El t} (hP : supp 𝓟 ⊆ n) (hQ : supp 𝓠 ⊆ n)
    (hh : supp h ⊆ n) (hp : p ∈ 𝓟.sat e) (hq : q ∈ 𝓠.sat e') (hqr : Join q r qr)
    (hpqr : Join p qr h) :
    (M₀.withGhostT El).RefNom n (two (exhA S₀ s 𝓟) (exhA S₀ t 𝓠) f)
      (two (exhA S₀ t 𝓠) (exhA S₀ s 𝓟) fun y x => f x y) h := by
  refine proof_refNom_two_advance (a := exhA S₀ s 𝓟) (b := exhA S₀ t 𝓠) (f := f)
    (withGhostT_equivariant hE) (withGhostT_noInvent hI hW1) hW1 hf ?_ ?_
    hh (proof_withGhostT_persAct_exhale hW1 hdQ) ?_
    (fun g w _ => proof_commAt_exhale_exhale hW1 hdP hdQ n w) ?_
  · rw [ActSig.supp_act]
    exact hP
  · rw [ActSig.supp_act]
    exact hQ
  · obtain ⟨rp, -, h1⟩ := join_assoc hqr (join_comm hpqr)
    rw [withGhostT_step_exhale_of hW1 hdQ (join_comm h1) hq]
    exact Option.some_ne_none _
  · intro g w B x w' h' hj hs hj'
    obtain ⟨p', hp', hjp', -⟩ := proof_exhale_step_part hW1 hdP hj hs hj'
    obtain ⟨-, hh'⟩ := hdP hjp' (join_comm hpqr) hp' hp
    subst hh'
    refine ⟨?_, ?_, ?_⟩
    · rw [withGhostT_step_exhale_of hW1 hdQ (join_comm hqr) hq]
      exact Option.some_ne_none _
    · obtain ⟨rg, -, h1⟩ := join_assoc hqr hj'
      exact ⟨_, withGhostT_step_exhale_of hW1 hdQ (join_comm h1) hq, Set.singleton_nonempty _⟩
    · intro g₁ w₁ B' y w₁' h'' hj₁ hs₁ hj₁'
      obtain ⟨p'', -, hjp'', -⟩ := proof_exhale_step_part hW1 hdQ hj₁ hs₁ hj₁'
      exact fun g' _ => room_of_join hjp'' g'

theorem proof_agreeNom_exhale_exhale {s t : Srt} {𝓟 : Fam 𝔸 (El s) W} {𝓠 : Fam 𝔸 (El t) W}
    (hdP : 𝓟.Determinate) (hdQ : 𝓠.Determinate) {n : Finset 𝔸} {h : W} {e : El s} {e' : El t}
    (hP : supp 𝓟 ⊆ n) (hQ : supp 𝓠 ⊆ n) (hh : supp h ⊆ n)
    (hpre : h ∈ star (𝓟.sat e) (star (𝓠.sat e') Set.univ)) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (exhaleT S₀ s 𝓟) fun x => Tree.bind (exhaleT S₀ t 𝓠) fun y => Tree.ret (x, y))
      (Tree.bind (exhaleT S₀ t 𝓠) fun y => Tree.bind (exhaleT S₀ s 𝓟) fun x => Tree.ret (x, y))
      h := by
  obtain ⟨p, qr, hp, ⟨q, r, hq, -, hqr⟩, hpqr⟩ := hpre
  obtain ⟨rp, h1, h2⟩ := join_assoc hqr (join_comm hpqr)
  exact agreeNom_iff.2
    ⟨proof_refNom_exhale_exhale hE hI hW1 hdP hdQ (f := Prod.mk) (fun _ _ _ => rfl) hP hQ hh hp hq hqr
      hpqr,
    proof_refNom_exhale_exhale hE hI hW1 hdQ hdP (f := fun y x => (x, y)) (fun _ _ _ => rfl) hQ hP hh
      hq hp (join_comm h1) h2⟩

theorem proof_agreeNom_new_comm {b : (ghostSig 𝔸 S₀ El W).Act}
    {f : 𝔸 → (ghostSig 𝔸 S₀ El W).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {n : Finset 𝔸} {h : W}
    (hb : supp b ⊆ n) (hh : supp h ⊆ n) (hPb : (M₀.withGhostT El).PersAct b)
    (h0b : (M₀.withGhostT El).step b h ≠ none) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.bind (Tree.op b) fun y => Tree.ret (f x y))
      (Tree.bind (Tree.op b) fun y => Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret (f x y)) h := by
  have hE' := withGhostT_equivariant (El := El) hE
  have hI' := withGhostT_noInvent (El := El) hI hW1
  have hsn : supp (𝔸 := 𝔸) (newA 𝔸 S₀ El W) ⊆ n := by
    rw [supp_newA]
    exact Finset.empty_subset _
  have h0n : ∀ w : W, (M₀.withGhostT El).step (newA 𝔸 S₀ El W) w ≠ none := fun w => by
    rw [withGhostT_step_new]
    exact Option.some_ne_none _
  refine agreeNom_iff.2 ⟨?_, ?_⟩
  · refine proof_refNom_two_delay (a := newA 𝔸 S₀ El W) (b := b) (f := f) hI' hW1 hf hsn hb hh
      (proof_withGhostT_persAct_new hW1) hPb (h0n h) h0b (fun g w _ => proof_commAt_new_left hI' b hb w) ?_
    intro g w B x w' h' hj hs hj'
    rw [proof_new_step_part hj hs hj']
    exact fun _ => id
  · refine proof_refNom_two_advance (a := b) (b := newA 𝔸 S₀ El W) (f := fun y x => f x y) hE' hI' hW1
      (fun π y x => hf π x y) hb hsn hh (proof_withGhostT_persAct_new hW1) (h0n h)
      (fun g w _ => proof_commAt_new_right b n w) ?_
    intro g w B x w' h' hj hs hj'
    refine ⟨h0n h', ⟨_, withGhostT_step_new w', newSet_nonempty w'⟩, ?_⟩
    intro g₁ w₁ B' y w₁' h'' hj₁ hs₁ hj₁'
    rw [proof_new_step_part hj₁ hs₁ hj₁']
    exact fun _ _ => id

theorem proof_agreeNom_new_comm_act {a : S₀.Act} (ha : M₀.LocalAct a) {n : Finset 𝔸} {h : W}
    (hn : supp a ⊆ n) (hh : supp h ⊆ n) (h0 : M₀.step a h ≠ none) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.bind (actT (El := El) a) fun y => Tree.ret (x, y))
      (Tree.bind (actT (El := El) a) fun y => Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret (x, y))
      h := by
  refine proof_agreeNom_new_comm hE hI hW1 (f := Prod.mk) (fun _ _ _ => rfl) ?_ hh
    (proof_withGhostT_persAct_act ha) ?_
  · rw [ActSig.supp_act]
    rw [ActSig.supp_act] at hn
    exact hn
  · have e := only_step_of (M := M₀.withGhost El) (𝒜 := TStep 𝔸 S₀ El W)
      (a := ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inl a.kind) a.arg) trivial h
    exact fun h1 => h0 (e.symm.trans h1)

theorem proof_agreeNom_new_comm_inhale {s : Srt} {𝓟 : Fam 𝔸 (El s) W} {n : Finset 𝔸} {h : W}
    (hP : supp 𝓟 ⊆ n) (hh : supp h ⊆ n) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.bind (inhaleT S₀ s 𝓟) fun y => Tree.ret (x, y))
      (Tree.bind (inhaleT S₀ s 𝓟) fun y => Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret (x, y))
      h := by
  refine proof_agreeNom_new_comm hE hI hW1 (b := inhA S₀ s 𝓟) (f := Prod.mk) (fun _ _ _ => rfl) ?_ hh
    (proof_withGhostT_persAct_inhale hW1 𝓟) ?_
  · rw [ActSig.supp_act]
    exact hP
  · rw [withGhostT_step_inhale]
    exact Option.some_ne_none _

theorem proof_agreeNom_new_comm_exhale {s : Srt} {𝓟 : Fam 𝔸 (El s) W} (hd : 𝓟.Determinate)
    {n : Finset 𝔸} {h : W} {e : El s} (hP : supp 𝓟 ⊆ n) (hh : supp h ⊆ n)
    (hpre : h ∈ star (𝓟.sat e) Set.univ) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.bind (exhaleT S₀ s 𝓟) fun y => Tree.ret (x, y))
      (Tree.bind (exhaleT S₀ s 𝓟) fun y => Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret (x, y))
      h := by
  obtain ⟨p, r, hp, -, hj⟩ := hpre
  refine proof_agreeNom_new_comm hE hI hW1 (b := exhA S₀ s 𝓟) (f := Prod.mk) (fun _ _ _ => rfl) ?_ hh
    (proof_withGhostT_persAct_exhale hW1 hd) ?_
  · rw [ActSig.supp_act]
    exact hP
  · rw [withGhostT_step_exhale_of hW1 hd (join_comm hj) hp]
    exact Option.some_ne_none _

theorem proof_agreeNom_new_comm_observe {s : Srt} {𝓟 : Fam 𝔸 (El s) W} (hfun : 𝓟.Functional)
    {n : Finset 𝔸} {h : W} {e : El s} (hP : supp 𝓟 ⊆ n) (hh : supp h ⊆ n)
    (hpre : h ∈ star (𝓟.sat e) Set.univ) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.bind (observeT S₀ s 𝓟) fun y => Tree.ret (x, y))
      (Tree.bind (observeT S₀ s 𝓟) fun y => Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret (x, y))
      h := by
  obtain ⟨p, r, hp, -, hj⟩ := hpre
  refine proof_agreeNom_new_comm hE hI hW1 (b := obsA S₀ s 𝓟) (f := Prod.mk) (fun _ _ _ => rfl) ?_ hh
    (proof_withGhostT_persAct_observe hW1 hfun) ?_
  · rw [ActSig.supp_act]
    exact hP
  · rw [withGhostT_step_observe_of hW1 hfun (join_comm hj) hp]
    exact Option.some_ne_none _

theorem proof_agreeNom_new_comm_new {n : Finset 𝔸} {h : W} (hh : supp h ⊆ n) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun x =>
        Tree.bind (newT 𝔸 S₀ El W) fun y => Tree.ret ((x, y) : 𝔸 × 𝔸))
      (Tree.bind (newT 𝔸 S₀ El W) fun y =>
        Tree.bind (newT 𝔸 S₀ El W) fun x => Tree.ret ((x, y) : 𝔸 × 𝔸)) h := by
  refine proof_agreeNom_new_comm hE hI hW1 (b := newA 𝔸 S₀ El W) (f := Prod.mk) (fun _ _ _ => rfl) ?_
    hh (proof_withGhostT_persAct_new hW1) ?_
  · rw [supp_newA]
    exact Finset.empty_subset _
  · rw [withGhostT_step_new]
    exact Option.some_ne_none _

end Laws

end Ghost

end Machine

end SSA

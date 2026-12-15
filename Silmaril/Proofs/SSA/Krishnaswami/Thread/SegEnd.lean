module

public import Silmaril.SSA.Krishnaswami.Thread.SegEnd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SegEnd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
theorem SegEnd.proof_of_ret {D D' : Finset 𝔸} {z z' : Z} {h h' : W}
    (hx : M.SegEnd D (Tree.ret z) h D' z' h') : z' = z ∧ h' = h ∧ D' = D := by
  generalize hc : (Tree.ret z : Tree S.R Z) = c at hx
  cases hx with
  | ret => exact ⟨(Tree.ret_inj hc).symm, rfl, rfl⟩
  | step => exact (Tree.ret_ne_node _ _ _ hc).elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
theorem SegEnd.proof_not_bot {D D' : Finset 𝔸} {z : Z} {h h' : W} :
    ¬ M.SegEnd D (⊥ : Tree S.R Z) h D' z h' := by
  intro hx
  generalize hc : (⊥ : Tree S.R Z) = c at hx
  cases hx with
  | ret => exact Tree.bot_ne_ret _ hc
  | step => exact Tree.bot_ne_node _ _ hc

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
theorem SegEnd.proof_subset {D D' : Finset 𝔸} {c : Tree S.R Z} {z : Z} {h h' : W}
    (hx : M.SegEnd D c h D' z h') : D ⊆ D' := by
  induction hx with
  | ret => exact subset_rfl
  | step _ _ _ _ _ ih =>
    exact (Finset.subset_union_left.trans Finset.subset_union_left).trans ih

theorem SegEnd.proof_supports {D D' : Finset 𝔸} {c : Tree S.R Z} {z : Z} {h h' : W}
    (hx : M.SegEnd D c h D' z h') (hs : Supports (↑D : Set 𝔸) c) :
    Supports (↑D' : Set 𝔸) (Tree.ret z : Tree S.R Z) := by
  induction hx with
  | ret => exact hs
  | @step D D' k v κ h g w w' h' h'' B b z _ _ _ _ _ ih =>
    refine ih (Tree.supports_sub_of_supports hs
      (Finset.subset_union_left.trans Finset.subset_union_left) ?_)
    refine supports_mono ?_ (supp_supports b)
    rw [supp_prod]
    exact Finset.coe_subset.2
      (Finset.subset_union_left.trans Finset.subset_union_right)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem SegEnd.proof_bind {D D₁ D' : Finset 𝔸} {c : Tree S.R X} {k : X → Tree S.R Y} {x : X} {y : Y}
    {h h₁ h' : W} (h1 : M.SegEnd D c h D₁ x h₁) (h2 : M.SegEnd D₁ (k x) h₁ D' y h') :
    M.SegEnd D (Tree.bind c k) h D' y h' := by
  induction h1 with
  | ret => rw [Tree.ret_bind]; exact h2
  | @step D D₁ k₀ v κ h g w w' h₀ h₁ B b x hw ha hd hw' _ ih =>
    have e : Tree.bind (Tree.node (R := S.R) ⟨k₀, v⟩ κ) k =
        Tree.node (R := S.R) ⟨k₀, v⟩ fun r => Tree.bind (κ r) k := Tree.bind_node _ _ _
    rw [e]
    exact SegEnd.step hw ha hd hw' (ih h2)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem SegEnd.proof_of_bind {D D' : Finset 𝔸} {c : Tree S.R X} {k : X → Tree S.R Y} {y : Y}
    {h h' : W} (hx : M.SegEnd D (Tree.bind c k) h D' y h') :
    ∃ D₁ x h₁, M.SegEnd D c h D₁ x h₁ ∧ M.SegEnd D₁ (k x) h₁ D' y h' := by
  generalize hT : Tree.bind c k = T at hx
  induction hx generalizing c with
  | ret D y h =>
    rcases c.cases with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hT
      exact (Tree.bot_ne_ret _ hT).elim
    · rw [Tree.ret_bind] at hT
      exact ⟨D, x, h, SegEnd.ret D x h, by rw [hT]; exact SegEnd.ret D y h⟩
    · rw [Tree.bind_node] at hT
      exact (Tree.ret_ne_node _ _ _ hT.symm).elim
  | @step D D' k₀ v κ h g w w' h₀ h₁ B b y hw ha hd hw' hrest ih =>
    rcases c.cases with rfl | ⟨x, rfl⟩ | ⟨a, κ₀, rfl⟩
    · rw [Tree.bot_bind] at hT
      exact (Tree.bot_ne_node _ _ hT).elim
    · rw [Tree.ret_bind] at hT
      exact ⟨D, x, h, SegEnd.ret D x h, by rw [hT]; exact SegEnd.step hw ha hd hw' hrest⟩
    · rw [Tree.bind_node] at hT
      obtain rfl : a = ⟨k₀, v⟩ := Tree.node_act_inj hT
      obtain rfl := Tree.node_inj hT
      obtain ⟨D₁, x, h₁', r1, r2⟩ := ih (c := κ₀ b) rfl
      exact ⟨D₁, x, h₁', SegEnd.step hw ha hd hw' r1, r2⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem Rounds.proof_of_silent {f : X → Tree S.R (Y ⊕ X)} {D D' : Finset 𝔸} {x x' : X} {y : Y}
    {h h' : W} (hs : Tree.Silent f x x') (hr : M.Rounds f D x' h D' y h') :
    M.Rounds f D x h D' y h' := by
  induction hs with
  | refl => exact hr
  | step e _ ih => exact Rounds.next (by rw [e]; exact SegEnd.ret D _ h) (ih hr)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem SegEnd.proof_of_dagger_bind {f : X → Tree S.R (Y ⊕ X)} {D D' : Finset 𝔸}
    {t : Tree S.R (Y ⊕ X)} {y : Y} {h h' : W}
    (hx : M.SegEnd D (Tree.bind t (Sum.elim Tree.ret (Tree.dagger f))) h D' y h') :
    M.SegEnd D t h D' (Sum.inl y) h' ∨
      ∃ D₁ x₁ h₁, M.SegEnd D t h D₁ (Sum.inr x₁) h₁ ∧ M.Rounds f D₁ x₁ h₁ D' y h' := by
  generalize hT : Tree.bind t (Sum.elim Tree.ret (Tree.dagger f)) = T at hx
  -- a tree that is a return to the loop, from the trees that are not
  have key : ∀ {D D' : Finset 𝔸} {T : Tree S.R Y} {y : Y} {h h' : W}, T ≠ ⊥ →
      (∀ t : Tree S.R (Y ⊕ X), (∀ x, t ≠ Tree.ret (Sum.inr x)) →
        Tree.bind t (Sum.elim Tree.ret (Tree.dagger f)) = T →
        M.SegEnd D t h D' (Sum.inl y) h' ∨
          ∃ D₁ x₁ h₁, M.SegEnd D t h D₁ (Sum.inr x₁) h₁ ∧ M.Rounds f D₁ x₁ h₁ D' y h') →
      ∀ t : Tree S.R (Y ⊕ X), Tree.bind t (Sum.elim Tree.ret (Tree.dagger f)) = T →
        M.SegEnd D t h D' (Sum.inl y) h' ∨
          ∃ D₁ x₁ h₁, M.SegEnd D t h D₁ (Sum.inr x₁) h₁ ∧ M.Rounds f D₁ x₁ h₁ D' y h' := by
    intro D D' T y h h' hTb hA t hT
    by_cases ht : ∃ x, t = Tree.ret (Sum.inr x)
    · obtain ⟨x, rfl⟩ := ht
      have e : Tree.dagger f x = T := by
        rw [← hT, Tree.ret_bind]
        rfl
      obtain ⟨x'', hsil, hne, he⟩ := Tree.dagger_ne_bot (c := f) (x := x) (by rw [e]; exact hTb)
      have hr : M.Rounds f D x'' h D' y h' := by
        rcases hA (f x'') hne (by rw [← Tree.dagger_fix, ← he, e]) with h1 | ⟨D₁, x₁, h₁, h1, h2⟩
        · exact Rounds.last h1
        · exact Rounds.next h1 h2
      exact Or.inr ⟨D, x, h, SegEnd.ret D _ h, Rounds.proof_of_silent hsil hr⟩
    · exact hA t (fun x e => ht ⟨x, e⟩) hT
  induction hx generalizing t with
  | ret D y h =>
    refine key (Tree.bot_ne_ret y).symm (fun t hne hT => ?_) t hT
    rcases t.cases with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hT
      exact (Tree.bot_ne_ret _ hT).elim
    · cases z with
      | inl y₀ =>
        rw [Tree.ret_bind] at hT
        obtain rfl : y₀ = y := Tree.ret_inj hT
        exact Or.inl (SegEnd.ret D _ h)
      | inr x => exact (hne x rfl).elim
    · rw [Tree.bind_node] at hT
      exact (Tree.ret_ne_node _ _ _ hT.symm).elim
  | @step D D' k₀ v κ h g w w' h₀ h₁ B b y hw ha hd hw' hrest ih =>
    refine key (Tree.bot_ne_node (⟨k₀, v⟩ : S.Act) κ).symm (fun t hne hT => ?_) t hT
    rcases t.cases with rfl | ⟨z, rfl⟩ | ⟨a, κ₀, rfl⟩
    · rw [Tree.bot_bind] at hT
      exact (Tree.bot_ne_node _ _ hT).elim
    · cases z with
      | inl y₀ =>
        rw [Tree.ret_bind] at hT
        exact (Tree.ret_ne_node _ _ _ hT).elim
      | inr x => exact (hne x rfl).elim
    · rw [Tree.bind_node] at hT
      obtain rfl : a = ⟨k₀, v⟩ := Tree.node_act_inj hT
      obtain rfl := Tree.node_inj hT
      rcases ih (t := κ₀ b) rfl with h1 | ⟨D₁, x₁, h₁', h1, h2⟩
      · exact Or.inl (SegEnd.step hw ha hd hw' h1)
      · exact Or.inr ⟨D₁, x₁, h₁', SegEnd.step hw ha hd hw' h1, h2⟩

theorem proof_acts_true (c : Tree S.R Z) : Acts (fun _ : S.Act => True) c :=
  ⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩

theorem SegEnd.proof_unframe (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D D' : Finset 𝔸}
    {c : Tree S.R Z} {z : Z} {h f hf hf' : W} (hs : Supports (↑D : Set 𝔸) c)
    (hnf : ¬ M.Faults c h) (hj : Join h f hf) (hx : M.SegEnd D c hf D' z hf') :
    ∃ h', Join h' f hf' ∧ M.SegEnd D c h D' z h' := by
  induction hx generalizing h with
  | ret D z hf => exact ⟨h, hj, SegEnd.ret D z h⟩
  | @step D D' k v κ hf g w w' hf₁ hf' B b z hw ha hd hw' _ ih =>
    obtain ⟨fg, hfg, hw₁⟩ := join_assoc hj hw
    obtain ⟨O, hO, hmem, hsub, hdw⟩ := ha
    have hstep : M.Step (Tree.node (R := S.R) ⟨k, v⟩ κ) w B (κ b) w' :=
      ⟨⟨k, v⟩, κ, O, b, rfl, hO, hmem, hsub, ⟨D, hs, hd⟩, hdw, rfl⟩
    obtain ⟨h₁, hj₁, -, hnf₁⟩ :=
      (persInv_acts hW (𝒜 := fun _ : S.Act => True) (X := Z) fun a _ => hP a).frame
        ⟨proof_acts_true _, hnf⟩ hw₁ hstep
    obtain ⟨x, hx1, hx2⟩ := join_assoc' hj₁ hfg
    obtain rfl : x = hf₁ := join_cancel hx2 hw'
    have hs' : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) (κ b) := by
      refine Tree.supports_sub_of_supports hs
        (Finset.subset_union_left.trans Finset.subset_union_left) ?_
      refine supports_mono ?_ (supp_supports b)
      rw [supp_prod]
      exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)
    obtain ⟨h', hj', hrun⟩ := ih hs' hnf₁ hx1
    exact ⟨h', hj', SegEnd.step hw₁ ⟨O, hO, hmem, hsub, hdw⟩ hd hj₁ hrun⟩

theorem ExitsAv.proof_segEnd (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D : Finset 𝔸}
    {c : Tree S.R Z} {z : Z} {h g w w' : W} {B : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) c)
    (hnf : ¬ M.Faults c h) (hj : Join h g w) (hx : M.ExitsAv D c w B z w') :
    ∃ D' h', M.SegEnd D c h D' z h' ∧ Join h' g w' := by
  induction hx generalizing h with
  | ret D z w => exact ⟨D, h, SegEnd.ret D z h, hj⟩
  | @step D c c' w w₁ w'' B N B' z hsN hd _ ih =>
    have hstep := hsN.step
    obtain ⟨a, κ, O, b, rfl, hO, hmem, hsub, hav, hdw, rfl, rfl⟩ := hsN
    obtain ⟨k, v⟩ := a
    obtain ⟨h₁, hj₁, -, hnf₁⟩ :=
      (persInv_acts hW (𝒜 := fun _ : S.Act => True) (X := Z) fun a _ => hP a).frame
        ⟨proof_acts_true _, hnf⟩ hj hstep
    have hb : Supports (↑(D ∪ supp w ∪ supp (b, w₁)) : Set 𝔸) b := by
      refine supports_mono ?_ (supp_supports b)
      rw [supp_prod]
      exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)
    obtain ⟨D', h', hrun, hj'⟩ := ih (Tree.supports_sub_of_supports hs
      (Finset.subset_union_left.trans Finset.subset_union_left) hb) hnf₁ hj₁
    exact ⟨D', h', SegEnd.step hj ⟨O, hO, hmem, hsub, hdw⟩ hd hj₁ hrun, hj'⟩

variable {Fml : Type u} [Nominal 𝔸 Fml]

theorem SegEnd.proof_thr_of_cut {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {h h' : W} (hs : Supports (↑D : Set 𝔸) c)
    (hx : M.SegEnd D (Tree.cut c) h D' (Sum.inr t) h') :
    ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
      (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
      t.1 = Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ := by
  generalize hT : Tree.cut c = T at hx
  generalize he : (Sum.inr t : Tree.End 𝔸 Fml S X) = e at hx
  induction hx generalizing c with
  | ret D z h =>
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_ret _ hT).elim
    · rw [Tree.cut_ret] at hT
      subst he
      cases Tree.ret_inj hT
    · rw [Tree.cut_node] at hT
      exact (Tree.ret_ne_node _ _ _ hT.symm).elim
    · rw [Tree.cut_thr] at hT
      subst he
      obtain rfl := Sum.inr.inj (Tree.ret_inj hT)
      exact ⟨k, v, κ, Tree.fs_val hs⟩
  | @step D D' k₀ v₀ κ₀ h g w w' h₀ h₁ B b z hw ha hd hw' hrest ih =>
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_node _ _ hT).elim
    · rw [Tree.cut_ret] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim
    · rw [Tree.cut_node] at hT
      cases (Tree.node_act_inj hT : (⟨k, v⟩ : S.Act) = ⟨k₀, v₀⟩)
      obtain rfl := Tree.node_inj hT
      have hb : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) b := by
        refine supports_mono ?_ (supp_supports b)
        rw [supp_prod]
        exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)
      exact ih (c := κ b) (Tree.supports_sub_of_supports (S := thrSigF 𝔸 Fml S) (k := .inl k₀)
        (κ := κ) hs (Finset.subset_union_left.trans Finset.subset_union_left) (r := b) hb) rfl he
    · rw [Tree.cut_thr] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim

end Machine

end SSA

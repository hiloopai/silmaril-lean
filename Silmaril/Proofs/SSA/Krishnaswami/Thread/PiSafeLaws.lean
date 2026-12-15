module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {Ψ : SegPred M}
  {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

omit [Infinite 𝔸] in
theorem proof_supports_ret_of_inl {s : Set 𝔸} {x : X}
    (h : Supports s (Tree.ret (Sum.inl x) : Tree S.R (Tree.End 𝔸 Fml S X))) :
    Supports s (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) := by
  rw [Tree.supports_ret_iff] at h ⊢
  intro π hπ
  have := h π hπ
  rw [Sum.smul_inl] at this
  exact Sum.inl.inj this

theorem SafeDF.proof_bind_end {R₀ : SafeRelD 𝔸 S W Fml X} {R : SafeRelD 𝔸 S W Fml Y}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D sd : Finset 𝔸} {p : Part 𝔸 W Fml}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (e : t.1 = Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ)
    (hg : ∀ a κ, t.1 = Tree.node a κ → gen a p) (hF : M.SafeDF sem R₀ Q Sp D t.1 p)
    (hmain : ∀ D' r p', D ⊆ D' → R₀ Q Sp D' (κ r) p' → R Q' Sp D' (Tree.bind (κ r) d) p')
    (hchild : ∀ D' r p' (Qf : Fml), D ⊆ D' → R₀ (fun _ => ∅) (fun _ => sem Qf) D' (κ r) p' →
      R (fun _ => ∅) (fun _ => sem Qf) D' (Tree.bind (κ r) d) p') :
    (∀ a κ', (Tree.fs 𝔸 (Tree.bind t.1 d)).1 = Tree.node a κ' → gen a p) ∧
      M.SafeDF sem R Q' Sp D (Tree.fs 𝔸 (Tree.bind t.1 d)).1 p := by
  have hsup := Tree.supports_bind hF.sup hd
  rw [← Finset.coe_union] at hsup
  have hsup' : Supports (↑D : Set 𝔸) (Tree.bind t.1 d) :=
    supports_mono (Finset.union_subset subset_rfl hsd) hsup
  have e' : Tree.bind t.1 d =
      Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ fun r => Tree.bind (κ r) d := by
    rw [e]
    exact Tree.bind_node _ _ _
  rw [Tree.fs_val hsup']
  refine ⟨fun a κ' ea => ?_, ?_⟩
  · rw [e'] at ea
    obtain rfl := Tree.node_act_inj ea
    exact hg _ κ e
  · rw [e'] at hsup' ⊢
    rw [e] at hF
    exact hF.node_map hsup' id hmain hchild

theorem PiSafe.proof_bind (hΨ : M.SegLaws Ψ) {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.PiSafe sem Ψ gen Q Sp D c p)
    (hk : ∀ D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q D' → M.PiSafe sem Ψ gen Q' Sp D' (d x) p') :
    M.PiSafe sem Ψ gen Q' Sp D (Tree.bind c d) p := by
  refine PiSafe.coind (fun Q' Sp D' t k =>
    ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (c : Tree (thrSigF 𝔸 Fml S).R X),
      t = Tree.bind c d ∧ D ⊆ D' ∧ M.PiSafe sem Ψ gen Q Sp D' c k ∧
      ∀ D'' x p', D ⊆ D'' →
        Supports (↑D'' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
        (x, p') ∈ Q D'' → M.PiSafe sem Ψ gen Q' Sp D'' (d x) p') ?_ ⟨Q, c, rfl, subset_rfl, hc, hk⟩
  rintro Q' Sp D' t k ⟨Q, c, rfl, hDD, hc, hk⟩
  have hF := hc.unfold
  have hsd' : sd ⊆ D' := hsd.trans hDD
  have hcut : Supports (↑D' : Set 𝔸) (Tree.cut c) := Tree.supports_cut hF.sup
  have hthen : FunSupports (↑D' : Set 𝔸)
      (Tree.cutThen (𝔸 := 𝔸) (Fml := Fml) (S := S) d) :=
    (Tree.funSupports_cutThen hd).mono (Finset.coe_subset.2 hsd')
  have hsup := Tree.supports_bind hF.sup hd
  rw [← Finset.coe_union] at hsup
  -- the second tree, at an end of the first that is an exit
  have hnext : ∀ D₁ x h₁, M.SegEnd D' (Tree.cut c) k.1 D₁ (Sum.inl x) h₁ →
      M.PiSafe sem Ψ gen Q' Sp D₁ (d x) (h₁, k.2) := fun D₁ x h₁ hx =>
    hk D₁ x (h₁, k.2) (hDD.trans hx.subset) (proof_supports_ret_of_inl (hx.supports hcut))
      (hF.exit D₁ x h₁ hx)
  refine ⟨supports_mono (Finset.union_subset subset_rfl hsd') hsup, ?_,
    fun D'' y h' hx => ?_, fun D'' t h' hx => ?_⟩
  · rw [Tree.cut_bind hF.sup]
    refine hΨ.bind hcut hthen hF.seg fun D₁ z h₁ hx => ?_
    cases z with
    | inl x => exact (hnext D₁ x h₁ hx).unfold.seg
    | inr t => exact hΨ.ret _ _ _
  · rw [Tree.cut_bind hF.sup] at hx
    obtain ⟨D₁, z, h₁, h1, h2⟩ := hx.of_bind
    cases z with
    | inl x => exact (hnext D₁ x h₁ h1).unfold.exit D'' y h' h2
    | inr t =>
      obtain ⟨e, -, -⟩ := SegEnd.of_ret (z := Sum.inr (Tree.fs 𝔸 (Tree.bind t.1 d))) h2
      cases e
  · rw [Tree.cut_bind hF.sup] at hx
    obtain ⟨D₁, z, h₁, h1, h2⟩ := hx.of_bind
    cases z with
    | inl x =>
      have hn := (hnext D₁ x h₁ h1).unfold.node D'' t h' h2
      exact ⟨hn.1, hn.2.mono fun _ _ _ _ _ h => Or.inr h⟩
    | inr t₀ =>
      obtain ⟨e, rfl, rfl⟩ := SegEnd.of_ret (z := Sum.inr (Tree.fs 𝔸 (Tree.bind t₀.1 d))) h2
      obtain rfl := Sum.inr.inj e
      obtain ⟨k₀, v, κ, et⟩ := h1.thr_of_cut hF.sup
      have hn := hF.node D'' t₀ h' h1
      exact SafeDF.proof_bind_end hd (hsd'.trans h1.subset) et hn.1 hn.2
        (fun D'' r p' hD h => Or.inl ⟨Q, κ r, rfl, (hDD.trans h1.subset).trans hD, h, hk⟩)
        (fun D'' r p' Qf hD h => Or.inl ⟨fun _ => ∅, κ r, rfl, (hDD.trans h1.subset).trans hD, h,
          fun _ _ _ _ _ hm => False.elim hm⟩)

theorem PiSafe.proof_frame (hΨ : M.SegLaws Ψ) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hgen : ∀ a (p f pf : Part 𝔸 W Fml), gen a p → Join p f pf → gen a pf)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hs : M.PiSafe sem Ψ gen Q Sp D c p) (hj : Join p f pf) :
    M.PiSafe sem Ψ gen (framePostD Q f) (frameStopD Sp f) D c pf := by
  refine PiSafe.coind (fun Q' Sp' D c k =>
    ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
      (h : Part 𝔸 W Fml), Q' = framePostD Q f ∧ Sp' = frameStopD Sp f ∧ Join h f k ∧
      M.PiSafe sem Ψ gen Q Sp D c h) ?_ ⟨Q, Sp, p, rfl, rfl, hj, hs⟩
  rintro Q' Sp' D c k ⟨Q, Sp, h, rfl, rfl, hj, hs⟩
  have hF := hs.unfold
  have hcut : Supports (↑D : Set 𝔸) (Tree.cut c) := Tree.supports_cut hF.sup
  refine ⟨hF.sup, hΨ.frame hF.seg hj.1, fun D' x h' hx => ?_, fun D' t h' hx => ?_⟩
  · obtain ⟨h₀, hj₀, hx₀⟩ := hx.unframe hW hP hcut (hΨ.safe hF.seg) hj.1
    exact ⟨(h₀, h.2), ⟨hj₀, hj.2⟩, hF.exit D' x h₀ hx₀⟩
  · obtain ⟨h₀, hj₀, hx₀⟩ := hx.unframe hW hP hcut (hΨ.safe hF.seg) hj.1
    have hn := hF.node D' t h₀ hx₀
    have hj' : Join ((h₀, h.2) : Part 𝔸 W Fml) f (h', k.2) := ⟨hj₀, hj.2⟩
    exact ⟨fun a κ e => hgen a _ f _ (hn.1 a κ e) hj',
      hn.2.frame hj' (fun _ _ p' _ hj'' h => Or.inl ⟨Q, Sp, p', rfl, rfl, hj'', h⟩)
        (fun _ _ _ _ h => Or.inr h)⟩

theorem PiSafe.proof_dagger (hΨ : M.SegLaws Ψ) {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}
    {sc : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p) ∈ J D → M.PiSafe sem Ψ gen (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.PiSafe sem Ψ gen Q Sp D (Tree.dagger c x) p := by
  have hres : FunSupports (↑sc : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c)) := hcs.resume
  have hfs : ∀ x, ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (c x) := fun x => ⟨_, hcs.apply x⟩
  -- the rest of a round, then the loop
  let R : SafeRelD 𝔸 S W Fml Y := fun Q' Sp' D t k =>
    ∃ (e : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) (J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)),
      t = Tree.bind e (Sum.elim Tree.ret (Tree.dagger c)) ∧ sc ⊆ D ∧
      M.PiSafe sem Ψ gen (fun D => sumPost (Q' D) (J' D)) Sp' D e k ∧
      ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
        (x, p) ∈ J' D → M.PiSafe sem Ψ gen (fun D => sumPost (Q' D) (J' D)) Sp' D (c x) p
  refine PiSafe.coind R ?_ ⟨Tree.ret (Sum.inr x), J,
    (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (Tree.dagger c))).symm, hsc,
    piSafe_ret (supports_ret_inr.2 hx) (hΨ.ret _ _ _) hm, hc⟩
  rintro Q' Sp' D t k ⟨e, J', rfl, hscD, he, hc'⟩
  have hF := he.unfold
  have hcut : Supports (↑D : Set 𝔸) (Tree.cut e) := Tree.supports_cut hF.sup
  -- the ends of a tree that is `π`-safe for the postcondition of the loop or the invariant
  have hA : ∀ (D₀ : Finset 𝔸) (e₀ : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) (h₀ : W), sc ⊆ D₀ →
      M.PiSafe sem Ψ gen (fun D => sumPost (Q' D) (J' D)) Sp' D₀ e₀ (h₀, k.2) →
      (∀ D₁ y h₁, M.SegEnd D₀ (Tree.cut e₀) h₀ D₁ (Sum.inl (Sum.inl y)) h₁ →
        (y, ((h₁, k.2) : Part 𝔸 W Fml)) ∈ Q' D₁) ∧
      (∀ D₁ x₁ h₁, M.SegEnd D₀ (Tree.cut e₀) h₀ D₁ (Sum.inl (Sum.inr x₁)) h₁ →
        sc ⊆ D₁ ∧ Supports (↑D₁ : Set 𝔸) (Tree.ret x₁ : Tree (thrSigF 𝔸 Fml S).R X) ∧
          (x₁, ((h₁, k.2) : Part 𝔸 W Fml)) ∈ J' D₁) ∧
      (∀ D₁ t h₁, M.SegEnd D₀ (Tree.cut e₀) h₀ D₁ (Sum.inr t) h₁ →
        (∀ a κ, (Tree.fs 𝔸 (Tree.bind t.1 (Sum.elim Tree.ret (Tree.dagger c)))).1 =
          Tree.node a κ → gen a (h₁, k.2)) ∧
        M.SafeDF sem (fun Q Sp D c p => R Q Sp D c p ∨ M.PiSafe sem Ψ gen Q Sp D c p) Q' Sp' D₁
          (Tree.fs 𝔸 (Tree.bind t.1 (Sum.elim Tree.ret (Tree.dagger c)))).1 (h₁, k.2)) := by
    intro D₀ e₀ h₀ hD₀ he₀
    have hF₀ := he₀.unfold
    have hcut₀ : Supports (↑D₀ : Set 𝔸) (Tree.cut e₀) := Tree.supports_cut hF₀.sup
    refine ⟨fun D₁ y h₁ hx => hF₀.exit D₁ (Sum.inl y) h₁ hx, fun D₁ x₁ h₁ hx =>
      ⟨hD₀.trans hx.subset, supports_ret_inr.1 (proof_supports_ret_of_inl (hx.supports hcut₀)),
        hF₀.exit D₁ (Sum.inr x₁) h₁ hx⟩, fun D₁ t h₁ hx => ?_⟩
    obtain ⟨k₀, v, κ, et⟩ := hx.thr_of_cut hF₀.sup
    have hn := hF₀.node D₁ t h₁ hx
    exact SafeDF.proof_bind_end hres (hD₀.trans hx.subset) et hn.1 hn.2
      (fun D'' r p' hD h => Or.inl ⟨κ r, J', rfl, (hD₀.trans hx.subset).trans hD, h, hc'⟩)
      (fun D'' r p' Qf hD h => Or.inl ⟨κ r, fun _ => ∅, rfl, (hD₀.trans hx.subset).trans hD,
        h.conseq (fun _ => Set.empty_subset _) (fun _ => subset_rfl),
        fun _ _ _ _ _ hm => False.elim hm⟩)
  -- an end of a round that returns to the loop is in the invariant
  have hC : ∀ D₂ x₂ h₂ D₃ x₃ h₃, sc ⊆ D₂ →
      Supports (↑D₂ : Set 𝔸) (Tree.ret x₂ : Tree (thrSigF 𝔸 Fml S).R X) →
      (x₂, ((h₂, k.2) : Part 𝔸 W Fml)) ∈ J' D₂ →
      M.SegEnd D₂ (Tree.bind (Tree.cut (c x₂)) (Tree.cutLoop c)) h₂ D₃ (Sum.inr x₃) h₃ →
      sc ⊆ D₃ ∧ Supports (↑D₃ : Set 𝔸) (Tree.ret x₃ : Tree (thrSigF 𝔸 Fml S).R X) ∧
        (x₃, ((h₃, k.2) : Part 𝔸 W Fml)) ∈ J' D₃ := by
    intro D₂ x₂ h₂ D₃ x₃ h₃ hD₂ hs₂ hm₂ hx
    obtain ⟨D₄, z, h₄, s1, s2⟩ := hx.of_bind
    rcases z with (y | x₄) | tt
    · obtain ⟨e, -, -⟩ := SegEnd.of_ret (z := Sum.inl (Sum.inl y)) s2
      cases e
    · obtain ⟨e, rfl, rfl⟩ := SegEnd.of_ret (z := Sum.inr x₄) s2
      obtain rfl := Sum.inr.inj e
      exact (hA D₂ (c x₂) h₂ hD₂ (hc' D₂ x₂ _ hD₂ hs₂ hm₂)).2.1 _ _ _ s1
    · obtain ⟨e, -, -⟩ := SegEnd.of_ret
        (z := Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind tt.1 (Sum.elim Tree.ret (Tree.dagger c)))))) s2
      cases e
  -- the ends of the rounds
  have hB : ∀ {D₁ D' : Finset 𝔸} {x₁ : X} {e' : Tree.End 𝔸 Fml S Y} {h₁ h' : W},
      M.Rounds (fun x => Tree.bind (Tree.cut (c x)) (Tree.cutLoop c)) D₁ x₁ h₁ D' e' h' →
      sc ⊆ D₁ → Supports (↑D₁ : Set 𝔸) (Tree.ret x₁ : Tree (thrSigF 𝔸 Fml S).R X) →
      (x₁, ((h₁, k.2) : Part 𝔸 W Fml)) ∈ J' D₁ →
      (∀ y, e' = Sum.inl y → (y, ((h', k.2) : Part 𝔸 W Fml)) ∈ Q' D') ∧
      (∀ t, e' = Sum.inr t → (∀ a κ, t.1 = Tree.node a κ → gen a (h', k.2)) ∧
        M.SafeDF sem (fun Q Sp D c p => R Q Sp D c p ∨ M.PiSafe sem Ψ gen Q Sp D c p) Q' Sp' D'
          t.1 (h', k.2)) := by
    intro D₁ D' x₁ e' h₁ h' hr
    induction hr with
    | @last D₁ D' x₁ e' h₁ h' hx =>
      intro hD₁ hs₁ hm₁
      have hA₁ := hA D₁ (c x₁) h₁ hD₁ (hc' D₁ x₁ _ hD₁ hs₁ hm₁)
      obtain ⟨D₄, z, h₄, s1, s2⟩ := hx.of_bind
      rcases z with (y | x₄) | tt
      · obtain ⟨e, rfl, rfl⟩ := SegEnd.of_ret (z := Sum.inl (Sum.inl y)) s2
        obtain rfl := Sum.inl.inj e
        exact ⟨fun y' e => (by cases e; exact hA₁.1 _ _ _ s1), fun t e => (by cases e)⟩
      · obtain ⟨e, -, -⟩ := SegEnd.of_ret (z := Sum.inr x₄) s2
        cases e
      · obtain ⟨e, rfl, rfl⟩ := SegEnd.of_ret
          (z := Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind tt.1 (Sum.elim Tree.ret (Tree.dagger c))))))
          s2
        obtain rfl := Sum.inl.inj e
        exact ⟨fun y' e => (by cases e), fun t e => (by cases e; exact hA₁.2.2 _ _ _ s1)⟩
    | @next D₁ D₂ D' x₁ x₂ e' h₁ h₂ h' hx _ ih =>
      intro hD₁ hs₁ hm₁
      obtain ⟨hD₂, hs₂, hm₂⟩ := hC _ _ _ _ _ _ hD₁ hs₁ hm₁ hx
      exact ih hD₂ hs₂ hm₂
  -- the ends of the tree
  have hE : ∀ D' (e' : Tree.End 𝔸 Fml S Y) h',
      M.SegEnd D (Tree.cut (Tree.bind e (Sum.elim Tree.ret (Tree.dagger c)))) k.1 D' e' h' →
      (∀ y, e' = Sum.inl y → (y, ((h', k.2) : Part 𝔸 W Fml)) ∈ Q' D') ∧
      (∀ t, e' = Sum.inr t → (∀ a κ, t.1 = Tree.node a κ → gen a (h', k.2)) ∧
        M.SafeDF sem (fun Q Sp D c p => R Q Sp D c p ∨ M.PiSafe sem Ψ gen Q Sp D c p) Q' Sp' D'
          t.1 (h', k.2)) := by
    intro D' e' h' hx
    have hA₀ := hA D e k.1 hscD he
    rw [Tree.cut_bind hF.sup] at hx
    obtain ⟨D₁, z, h₁, s1, s2⟩ := hx.of_bind
    rcases z with (y | x₁) | tt
    · have s2' : M.SegEnd D₁ (Tree.ret (Sum.inl y) : Tree S.R (Tree.End 𝔸 Fml S Y)) h₁ D' e' h' := by
        have e0 : Tree.cutThen (𝔸 := 𝔸) (Fml := Fml) (S := S)
            (Sum.elim Tree.ret (Tree.dagger c)) (Sum.inl (Sum.inl y)) = Tree.ret (Sum.inl y) :=
          Tree.cut_ret y
        rwa [e0] at s2
      obtain ⟨rfl, rfl, rfl⟩ := s2'.of_ret
      exact ⟨fun y' e => (by cases e; exact hA₀.1 _ _ _ s1), fun t e => (by cases e)⟩
    · have e0 : Tree.cutThen (𝔸 := 𝔸) (Fml := Fml) (S := S)
          (Sum.elim Tree.ret (Tree.dagger c)) (Sum.inl (Sum.inr x₁)) =
          Tree.bind (Tree.ret (Sum.inr x₁) : Tree S.R (Tree.End 𝔸 Fml S Y ⊕ X)) (Sum.elim Tree.ret
            (Tree.dagger fun x => Tree.bind (Tree.cut (c x)) (Tree.cutLoop c))) :=
        (Tree.cut_dagger c hfs x₁).trans (Tree.ret_bind
          (Sum.inr x₁ : Tree.End 𝔸 Fml S Y ⊕ X) (Sum.elim Tree.ret
            (Tree.dagger fun x => Tree.bind (Tree.cut (c x)) (Tree.cutLoop c)))).symm
      rw [e0] at s2
      rcases s2.of_dagger_bind with s3 | ⟨D₂, x₂, h₂, s3, hr⟩
      · obtain ⟨e, -, -⟩ := s3.of_ret
        cases e
      · obtain ⟨e, rfl, rfl⟩ := s3.of_ret
        obtain rfl := Sum.inr.inj e
        obtain ⟨hD₁, hs₁, hm₁⟩ := hA₀.2.1 _ _ _ s1
        exact hB hr hD₁ hs₁ hm₁
    · obtain ⟨rfl, rfl, rfl⟩ := SegEnd.of_ret
        (z := Sum.inr (Tree.fs 𝔸 (Tree.bind tt.1 (Sum.elim Tree.ret (Tree.dagger c))))) s2
      exact ⟨fun y' e => (by cases e), fun t e => (by cases e; exact hA₀.2.2 _ _ _ s1)⟩
  have hsup := Tree.supports_bind hF.sup hres
  rw [← Finset.coe_union] at hsup
  refine ⟨supports_mono (Finset.union_subset subset_rfl hscD) hsup, ?_,
    fun D' y h' hx => (hE D' _ h' hx).1 y rfl, fun D' t h' hx => (hE D' _ h' hx).2 t rfl⟩
  rw [Tree.cut_bind hF.sup]
  refine hΨ.bind hcut ((Tree.funSupports_cutThen hres).mono (Finset.coe_subset.2 hscD)) hF.seg
    fun D₁ z h₁ hx => ?_
  rcases z with (y | x₁) | tt
  · show Ψ _ D₁ (Tree.cut (Tree.ret y)) h₁
    rw [Tree.cut_ret]
    exact hΨ.ret _ _ _
  · show Ψ _ D₁ (Tree.cut (Tree.dagger c x₁)) h₁
    rw [Tree.cut_dagger c hfs x₁]
    obtain ⟨hD₁, hs₁, hm₁⟩ := (hA D e k.1 hscD he).2.1 _ _ _ hx
    refine hΨ.dagger (I := fun D x h =>
        Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) ∧
          (x, ((h, k.2) : Part 𝔸 W Fml)) ∈ J' D) (D₀ := sc) (Tree.funSupports_cutRound hcs)
      (fun D₂ x₂ h₂ hD₂ hI => ?_) D₁ x₁ h₁ hD₁ ⟨hs₁, hm₁⟩
    obtain ⟨hs₂, hm₂⟩ := hI
    have hp := (hc' D₂ x₂ (h₂, k.2) hD₂ hs₂ hm₂).unfold
    have hcut₂ : Supports (↑D₂ : Set 𝔸) (Tree.cut (c x₂)) := Tree.supports_cut hp.sup
    have hloop : FunSupports (↑D₂ : Set 𝔸) (Tree.cutLoop (𝔸 := 𝔸) (Fml := Fml) (S := S) c) :=
      (Tree.funSupports_cutLoop hcs).mono (Finset.coe_subset.2 hD₂)
    refine ⟨?_, hΨ.bind hcut₂ hloop hp.seg fun D₃ z h₃ _ => ?_, fun D₃ x₃ h₃ hx₃ => ?_⟩
    · have := Tree.supports_bind hcut₂ hloop
      rwa [Set.union_self] at this
    · rcases z with (y | x₃) | tt <;> exact hΨ.ret _ _ _
    · obtain ⟨-, h1, h2⟩ := hC _ _ _ _ _ _ hD₂ hs₂ hm₂ hx₃
      exact ⟨h1, h2⟩
  · exact hΨ.ret _ _ _

end Machine

end SSA

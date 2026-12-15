module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeTEq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X] {Z : Type u} [Nominal 𝔸 Z]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem SafeD.proof_reachesAv_cut (hI : M.NoInvent) {τ : Tok 𝔸 Fml} {g : W} {D₁ : Finset 𝔸}
    {T T' : Tree S.R (Tree.End 𝔸 Fml S X)} {w w' : W} (hr : M.ReachesAv D₁ T w T' w') :
    ∀ {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W}, Tree.cut c = T → D ⊆ D₁ →
      supp w ⊆ D₁ → Supports (↑D₁ : Set 𝔸) T → M.SafeD sem Q Sp D c (h, τ) → Join h g w →
      ∃ (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (h₁ : W) (D' : Finset 𝔸), Tree.cut c₁ = T' ∧
        Join h₁ g w' ∧ M.SafeD sem Q Sp D' c₁ (h₁, τ) := by
  induction hr with
  | refl D₁ T w =>
    intro D c h hT _ _ _ hs hj
    exact ⟨c, h, D, hT, hj, hs⟩
  | @step D₁ T T' T'' w w' w'' B N hst hd _ ih =>
    intro D c h hT hD hw hsup hs hj
    obtain ⟨c₁, h₁, hT₁, hj₁, D', hD', hs₁⟩ := hs.cut_step hI hT hst.step hj hd hD hw hsup
    obtain ⟨a, κ, O, b, rfl, -, -, hsub, -, -, rfl, rfl⟩ := hst
    refine ih hT₁ (hD'.trans ?_) ?_ ?_ hs₁ hj₁
    · exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
        (hsub.trans Finset.subset_union_right)
    · rw [supp_prod]
      exact Finset.subset_union_right.trans Finset.subset_union_right
    · refine Tree.supports_sub_of_supports hsup
        (Finset.subset_union_left.trans Finset.subset_union_left) ?_
      refine supports_mono ?_ (supp_supports b)
      rw [supp_prod]
      exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)

theorem SafeD.proof_not_faults_cut (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {g w : W}
    (hs : M.SafeD sem Q Sp D c p) (hj : Join p.1 g w) : ¬ M.Faults (Tree.cut c) w := by
  intro hf
  obtain ⟨T', w', a, κ, hr, rfl, hnone⟩ :=
    Halts.avoiding hE (P := fun a w => M.step a w = none) (fun π a w h => hE.fault π a w h)
      ((faults_iff_halts M _ _).1 hf) (D ∪ supp w)
  obtain ⟨c₁, h₁, D', hT, hj₁, hs₁⟩ := SafeD.proof_reachesAv_cut hI (τ := p.2) hr rfl
    Finset.subset_union_left Finset.subset_union_right
    (supports_mono Finset.subset_union_left (Tree.supports_cut hs.supports)) hs hj
  rcases Tree.thr_cases c₁ with rfl | ⟨x, rfl⟩ | ⟨k₁, v, κ₁, rfl⟩ | ⟨k₁, v, κ₁, rfl⟩
  · rw [Tree.cut_bot] at hT
    exact Tree.bot_ne_node _ _ hT
  · rw [Tree.cut_ret] at hT
    exact Tree.ret_ne_node _ _ _ hT
  · rw [Tree.cut_node] at hT
    obtain rfl := Tree.node_act_inj hT
    exact (hs₁.unfold.base k₁ v κ₁ rfl g w' hj₁).1 hnone
  · rw [Tree.cut_thr] at hT
    exact Tree.ret_ne_node _ _ _ hT

section Fin

variable {D D' D₁ De D₂ B B' G' G₂' G₃ F₁ sw sb : Finset 𝔸}

omit [Infinite 𝔸] in
private theorem fin_next (hd : Disjoint (D₁ \ D) D') :
    Disjoint ((D₁ ∪ (D ∪ sw ∪ sb)) \ (D ∪ sw ∪ sb)) D' := by
  rw [Finset.disjoint_left] at hd ⊢
  intro a ha
  have h1 := @hd a
  simp only [Finset.mem_union, Finset.mem_sdiff] at ha h1
  tauto

omit [Infinite 𝔸] in
private theorem fin_dis (hB : B ⊆ sb) (hsub : D ∪ sw ∪ sb ⊆ D') (hd : Disjoint B D)
    (hdis : Disjoint (D₁ \ D) D') : Disjoint B D₁ := by
  rw [Finset.disjoint_left] at hd hdis ⊢
  intro a ha
  have h1 := @hB a
  have h2 := @hsub a
  have h3 := @hd a
  have h4 := @hdis a
  simp only [Finset.mem_union, Finset.mem_sdiff] at h2 h4
  tauto

omit [Infinite 𝔸] in
private theorem fin_sub (hB : B ⊆ sb) : D₁ ∪ B ⊆ D₁ ∪ (D ∪ sw ∪ sb) := by
  intro a ha
  have h1 := @hB a
  simp only [Finset.mem_union] at ha ⊢
  tauto

omit [Infinite 𝔸] in
private theorem fin_dis₁ (hDD' : D ⊆ D') (hB : B ⊆ D')
    (hdis : Disjoint (De \ D) (D' ∪ G' ∪ F₁)) (hdB : Disjoint (B' \ B) (G' ∪ F₁)) :
    Disjoint G' ((De ∪ (B ∪ B')) \ D') := by
  rw [Finset.disjoint_left] at hdis hdB ⊢
  intro a ha hb
  have h1 := @hDD' a
  have h2 := @hB a
  have h3 := @hdis a
  have h4 := @hdB a
  simp only [Finset.mem_union, Finset.mem_sdiff] at hb h3 h4
  tauto

omit [Infinite 𝔸] in
private theorem fin_dis₂ (hDD' : D ⊆ D') (hB : B ⊆ D')
    (hdis : Disjoint (De \ D) (D' ∪ G' ∪ F₁)) (hdB : Disjoint (B' \ B) (G' ∪ F₁))
    (hD₂ : D₂ ⊆ De ∪ B') : Disjoint G' (D₂ \ D') := by
  rw [Finset.disjoint_left] at hdis hdB ⊢
  intro a ha hb
  have h1 := @hDD' a
  have h2 := @hB a
  have h3 := @hdis a
  have h4 := @hdB a
  have h5 := @hD₂ a
  simp only [Finset.mem_union, Finset.mem_sdiff] at hb h3 h4 h5
  tauto

omit [Infinite 𝔸] in
private theorem fin_dis₃ (hDD' : D ⊆ D') (hB : B ⊆ D') (hDG : D' ⊆ G')
    (hdis : Disjoint (De \ D) (D' ∪ G' ∪ F₁)) (hdB : Disjoint (B' \ B) (G' ∪ F₁))
    (hG₂ : G₂' ⊆ De ∪ (B ∪ B') ∪ G') : Disjoint ((G₂' ∪ G') \ G') F₁ := by
  rw [Finset.disjoint_left] at hdis hdB ⊢
  intro a ha hb
  have h1 := @hDD' a
  have h2 := @hB a
  have h3 := @hdis a
  have h4 := @hdB a
  have h5 := @hG₂ a
  have h6 := @hDG a
  simp only [Finset.mem_union, Finset.mem_sdiff] at ha h3 h4 h5
  tauto

omit [Infinite 𝔸] in
private theorem fin_sub₃ (hD₂ : D₂ ⊆ De ∪ B') (hG₃ : G₃ ⊆ D₂ ∪ G')
    (hG : De ∪ (B ∪ B') ⊆ G₂') : G₃ ⊆ G₂' ∪ G' := by
  intro a ha
  have h1 := @hD₂ a
  have h2 := @hG₃ a ha
  have h3 := @hG a
  simp only [Finset.mem_union] at h1 h2 h3 ⊢
  tauto

end Fin

theorem SegEnd.proof_aexits_triv (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {D D' : Finset 𝔸}
    {c : Tree S.R Z} {z : Z} {h h' : W} (hx : M.SegEnd D c h D' z h') :
    ∀ {D₁ : Finset 𝔸}, Supports (↑D : Set 𝔸) c → ¬ M.Faults c h → D ⊆ D₁ →
      Disjoint (D₁ \ D) D' →
      ∃ B, B ⊆ D' ∧ M.AExits (Env.triv 𝔸 W) D₁ c h PUnit.unit B ∅ z h' PUnit.unit := by
  induction hx with
  | ret D z h =>
    intro D₁ _ _ _ _
    exact ⟨∅, Finset.empty_subset _, AExits.ret _ _ _ _⟩
  | @step D D' k v κ h g w w' h₁ h'' B b z hw ha hd hw' hrest ih =>
    intro D₁ hs hnf hDD hdis
    obtain ⟨O, hO, hmem, hsub, hdw⟩ := ha
    have hstep : M.Step (Tree.node (R := S.R) ⟨k, v⟩ κ) w B (κ b) w' :=
      ⟨⟨k, v⟩, κ, O, b, rfl, hO, hmem, hsub, ⟨D, hs, hd⟩, hdw, rfl⟩
    have halone : M.Step (Tree.node (R := S.R) ⟨k, v⟩ κ) h B (κ b) h₁ :=
      (persInv_acts hW (𝒜 := fun _ : S.Act => True) (X := Z) fun a _ => hP a).step_alone
        ⟨acts_true _, hnf⟩ hw hstep hw'
    have hs' : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) (κ b) := by
      refine Tree.supports_sub_of_supports hs
        (Finset.subset_union_left.trans Finset.subset_union_left) ?_
      refine supports_mono ?_ (supp_supports b)
      rw [supp_prod]
      exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)
    obtain ⟨B₂, hB₂, ex⟩ := ih (D₁ := D₁ ∪ (D ∪ supp w ∪ supp (b, w'))) hs'
      (fun hf => hnf (Halts.step halone hf)) Finset.subset_union_right (fin_next hdis)
    refine ⟨B ∪ B₂, Finset.union_subset ((hsub.trans Finset.subset_union_right).trans
      hrest.subset) hB₂, ?_⟩
    exact AExits.step (join_emp h) halone (join_emp h₁) (fin_dis hsub hrest.subset hd hdis)
      ((ex.runs.anti (fin_sub hsub)).exits rfl)

variable {R : TEqRel 𝔸 S W Fml X} {G : Finset 𝔸} {p : Part 𝔸 W Fml}

theorem EndRel.proof_of_node {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {e' : Tree.End 𝔸 Fml S X}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (h : EndRel sem R Q Sp G (Sum.inr t) e' p)
    (ht : t.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) :
    ∃ (t' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
      e' = Sum.inr t' ∧ t'.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' ∧
        NodeRel sem R Q Sp G k v κ κ' p := by
  rcases h with ⟨x, e, -⟩ | ⟨t₁, t', k₁, v₁, κ₁, κ', e1, e2, e3, e4, hn⟩
  · cases e
  · obtain rfl := Sum.inr.inj e1
    rw [ht] at e3
    obtain rfl : k = k₁ := Sum.inr.inj (Tree.node_kind_eq e3)
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e3
    exact ⟨t', κ', e2, e4, hn⟩

theorem TEq.proof_segEnd (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {D De D'' D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {e : Tree.End 𝔸 Fml S X} {h' : W} (hteq : M.TEq sem Q Sp De c c' p)
    (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D'' : Set 𝔸) c') (hDe : D ⊆ De)
    (hD'' : D'' ⊆ De) (hx : M.SegEnd D (Tree.cut c) p.1 D' e h') (hdis : Disjoint (De \ D) D')
    (F : Finset 𝔸) :
    ∃ (B B' D₂ : Finset 𝔸) (e' : Tree.End 𝔸 Fml S X), B ⊆ D' ∧ Disjoint (B' \ B) F ∧
      D₂ ⊆ De ∪ B' ∧ M.SegEnd D'' (Tree.cut c') p.1 D₂ e' h' ∧
      EndRel sem (M.TEq sem) Q Sp (De ∪ (B ∪ B')) e e' (h', p.2) := by
  have hF := hteq.unfold
  have hnf : ¬ M.Faults (Tree.cut c) p.1 := hF.safe.proof_not_faults_cut hE hI (join_emp p.1)
  have hnf' : ¬ M.Faults (Tree.cut c') p.1 := hF.safe'.proof_not_faults_cut hE hI (join_emp p.1)
  obtain ⟨B, hB, ex⟩ := hx.proof_aexits_triv hW hP (Tree.supports_cut hc) hnf hDe hdis
  obtain ⟨B', e', ex', hdB, hrel⟩ := hF.seg.left.exits (Env.triv 𝔸 W) De PUnit.unit subset_rfl
    (Env.triv_named De) (Env.triv_supports _ _) (Env.triv_fits _ _) B ∅ e h' PUnit.unit ex F
  have k' : AKnown (Env.triv 𝔸 W) De (Tree.cut c') p.1 PUnit.unit :=
    ⟨Env.triv_named De, Tree.supports_cut hF.safe'.supports, supp_fst_sub hF.part,
      Env.triv_supports _ _⟩
  obtain ⟨D₂, h₁, hx', hj₁, hD₂⟩ := ex'.segEnd hI hW hP (g := emp) k' hD''
    (Tree.supports_cut hc') hnf' (join_emp p.1)
  obtain rfl : h' = h₁ := join_func hj₁ (join_emp h₁)
  have hrel' : EndRel sem (M.TEq sem) Q Sp (De ∪ ∅ ∪ (B ∪ B')) e e' (h', p.2) := hrel
  rw [Finset.union_empty] at hD₂ hrel'
  exact ⟨B, B', D₂, e', hB, hdB, hD₂, hx', hrel'⟩

section Gives

variable {G' G₂ : Finset 𝔸} {p' : Part 𝔸 W Fml} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
  {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}

omit [Infinite 𝔸] in
private theorem ch_not_mem {a : 𝔸} (hd : Disjoint (insert a G) (G₂ \ G)) (ha : a ∉ G) :
    a ∉ G₂ := fun h =>
  Finset.disjoint_left.1 hd (Finset.mem_insert_self a G) (Finset.mem_sdiff.2 ⟨h, ha⟩)

omit [Infinite 𝔸] in
private theorem ch_insert (a : 𝔸) : insert a G₂ ⊆ G₂ ∪ insert a G := fun b hb => by
  simp only [Finset.mem_insert, Finset.mem_union] at hb ⊢
  tauto

omit [Infinite 𝔸] in
private theorem ch_union (T : Finset 𝔸) : G₂ ∪ T ⊆ G₂ ∪ (G ∪ T) := fun b hb => by
  simp only [Finset.mem_union] at hb ⊢
  tauto

theorem Gives.proof_change_le (h : Gives sem G p k v r m G' p') (hd : Disjoint G' (G₂ \ G)) :
    ∃ G₂', Gives sem G₂ p k v r m G₂' p' ∧ G₂ ⊆ G₂' ∧ G₂' ⊆ G₂ ∪ G' := by
  cases k with
  | fork =>
    obtain ⟨pc, pp, hpc, hj, a, ha, rfl, h⟩ := h
    exact ⟨_, ⟨pc, pp, hpc, hj, a, ch_not_mem hd ha, rfl, h⟩, Finset.subset_insert _ _,
      ch_insert a⟩
  | stop => exact h.elim
  | join =>
    obtain ⟨Qf, p₀, pq, h1, h2, h3, hm, rfl⟩ := h
    exact ⟨_, ⟨Qf, p₀, pq, h1, h2, h3, hm, rfl⟩, Finset.subset_union_left, ch_union _⟩
  | detach =>
    obtain ⟨Qf, h1, h2, hm, rfl⟩ := h
    exact ⟨_, ⟨Qf, h1, h2, hm, rfl⟩, subset_rfl, Finset.subset_union_left⟩
  | newlock =>
    obtain ⟨pR, p₀, h1, h2, h3, h4, hm, rfl⟩ := h
    exact ⟨_, ⟨pR, p₀, h1, h2, ch_not_mem (𝔸 := 𝔸) hd h3, h4, hm, rfl⟩,
      Finset.subset_insert (α := 𝔸) r G₂, ch_insert (𝔸 := 𝔸) r⟩
  | acquire =>
    obtain ⟨cl, p₀, pR, p₁, h1, h2, h3, h4, h5, hm, rfl⟩ := h
    exact ⟨_, ⟨cl, p₀, pR, p₁, h1, h2, h3, h4, h5, hm, rfl⟩, Finset.subset_union_left,
      ch_union _⟩
  | release =>
    obtain ⟨cl, p₀, pR, p₁, h1, h2, h3, h4, h5, hm, rfl⟩ := h
    exact ⟨_, ⟨cl, p₀, pR, p₁, h1, h2, h3, h4, h5, hm, rfl⟩, subset_rfl,
      Finset.subset_union_left⟩
  | destroy =>
    obtain ⟨Rf, p₀, pR, h1, h2, h3, hm, rfl⟩ := h
    exact ⟨_, ⟨Rf, p₀, pR, h1, h2, h3, hm, rfl⟩, Finset.subset_union_left, ch_union _⟩

end Gives

theorem SafeDF.proof_of_gives {R₀ R : SafeRelD 𝔸 S W Fml X}
    {Q₀ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp₀ : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hF : M.SafeDF sem R₀ Q₀ Sp₀ D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hstop : k = .stop → p ∈ Sp D)
    (h : ∀ (r : ThrKind.Ret 𝔸 k) (m : EndMode Fml) (G' : Finset 𝔸) (p' : Part 𝔸 W Fml),
      Gives sem D p k v r m G' p' → R (m.post Q) (m.stop sem Sp) G' (κ r) p') :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  cases k with
  | fork =>
    obtain ⟨P, Qf⟩ : Fml × Fml := v
    obtain ⟨hP, pc, pp, hpc, hj, -⟩ := hF.fork P Qf κ rfl
    exact safeDF_fork hF.sup hP hpc hj fun a ha =>
      ⟨h (Sum.inr PUnit.unit) (.child Qf) (insert a D) pc
          ⟨pc, pp, hpc, hj, a, ha, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩,
        fun pp' hpp => h (Sum.inl a) .main (insert a D) pp'
          ⟨pc, pp, hpc, hj, a, ha, rfl, Or.inr ⟨rfl, rfl, hpp⟩⟩⟩
  | stop =>
    obtain ⟨⟩ := v
    exact safeDF_stop hF.sup (hstop rfl)
  | join =>
    obtain ⟨Qf, p₀, hj, -⟩ := hF.join v κ rfl
    exact safeDF_join hF.sup hj fun pq hpq p' hp' =>
      h PUnit.unit .main _ p' ⟨Qf, p₀, pq, hj, hpq, hp', rfl, rfl⟩
  | detach =>
    obtain ⟨Qf, p₀, hj, he, -⟩ := hF.detach v κ rfl
    exact safeDF_detach hF.sup hj he (h PUnit.unit .main D p₀ ⟨Qf, hj, he, rfl, rfl⟩)
  | newlock =>
    obtain ⟨hP, pR, p₀, hm, hj, -⟩ := hF.newlock v κ rfl
    exact safeDF_newlock hF.sup hP hm hj fun ℓ hl p' hp' =>
      h ℓ .main _ p' ⟨pR, p₀, hm, hj, hl, hp', rfl, rfl⟩
  | acquire =>
    obtain ⟨cl, p₀, hh, hj, -⟩ := hF.acquire v κ rfl
    exact safeDF_acquire hF.sup hh hj fun pR hpR p₁ p' h1 h2 =>
      h PUnit.unit .main _ p' ⟨cl, p₀, pR, p₁, hh, hj, hpR, h1, h2, rfl, rfl⟩
  | release =>
    obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', -⟩ := hF.release v κ rfl
    exact safeDF_release hF.sup hh hj hm hj' fun p' hp' =>
      h PUnit.unit .main D p' ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hp', rfl, rfl⟩
  | destroy =>
    obtain ⟨Rf, p₀, hj, -⟩ := hF.destroy v κ rfl
    exact safeDF_destroy hF.sup hj fun pR hpR p' hp' =>
      h PUnit.unit .main _ p' ⟨Rf, p₀, pR, hj, hpR, hp', rfl, rfl⟩

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

theorem PiSafe.proof_of_teq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p)
    (hK : KeepsSeg M sem Ψ gen) {Q₀ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp₀ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    (hQ : ∀ D₁ D₂ y, y ∈ Q D₁ → supp y.2 ⊆ D₂ → y ∈ Q D₂)
    (hSp : ∀ D₁ D₂ y, y ∈ Sp D₁ → supp y ⊆ D₂ → y ∈ Sp D₂) (hL : LocksPrecise sem p)
    (h : M.TEq sem Q₀ Sp₀ D c c' p) (hs : M.PiSafe sem Ψ gen Q Sp D c' p) :
    M.PiSafe sem Ψ gen Q Sp D c p := by
  have hF := h.unfold
  refine PiSafe.coind (fun Q Sp D c p =>
      M.SafeD sem (fun _ => Set.univ) (fun _ => Set.univ) D c p ∧ supp p ⊆ D ∧
      LocksPrecise sem p ∧ (∀ D₁ D₂ y, y ∈ Q D₁ → supp y.2 ⊆ D₂ → y ∈ Q D₂) ∧
      (∀ D₁ D₂ y, y ∈ Sp D₁ → supp y ⊆ D₂ → y ∈ Sp D₂) ∧
      ∀ F : Finset 𝔸, ∃ (c' : Tree (thrSigF 𝔸 Fml S).R X) (De D'' : Finset 𝔸), D ⊆ De ∧
        D'' ⊆ De ∧ supp p ⊆ D'' ∧ Disjoint (De \ D) F ∧
        M.TEq sem (fun _ => Set.univ) (fun _ => Set.univ) De c c' p ∧
        M.PiSafe sem Ψ gen Q Sp D'' c' p) ?_
    ⟨hF.safe.weaken subset_rfl (fun _ _ _ _ _ => Set.mem_univ _)
        (fun _ _ _ _ _ => Set.mem_univ _), hF.part, hL, hQ, hSp, fun F =>
      ⟨c', D, D, subset_rfl, subset_rfl, hF.part,
        by rw [Finset.sdiff_self]; exact Finset.disjoint_empty_left _,
        h.weaken subset_rfl (fun _ _ _ _ _ => Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _),
        hs⟩⟩
  clear hF h hs hQ hSp hL
  rintro Q Sp D c p ⟨hsafe, hp, hL, hQ, hSp, hall⟩
  have hsup := hsafe.supports
  have hpart : ∀ {D₀ D' : Finset 𝔸} {c₀ : Tree (thrSigF 𝔸 Fml S).R X}
      {e : Tree.End 𝔸 Fml S X} {h' : W}, supp p ⊆ D₀ →
      M.SegEnd D₀ (Tree.cut c₀) p.1 D' e h' → supp ((h', p.2) : Part 𝔸 W Fml) ⊆ D' :=
    fun hp₀ hx => by
      rw [supp_prod]
      exact Finset.union_subset (hx.supp_sub hW (supp_fst_sub hp₀))
        ((supp_snd_sub hp₀).trans hx.subset)
  refine ⟨hsup, ?_, fun D' x h' hx => ?_, fun D' t h' hx => ?_⟩
  · -- the first segment
    obtain ⟨c', De, D'', hDe, hD'', hp'', -, hteq, hpi⟩ := hall ∅
    exact hK hDe hD'' hsafe hp hp'' hteq hpi
  · -- an exit
    obtain ⟨c', De, D'', hDe, hD'', hp'', hdis, hteq, hpi⟩ := hall D'
    obtain ⟨B, B', D₂, e', -, -, -, hx', hrel⟩ :=
      hteq.proof_segEnd hE hI hW hP hsup hpi.supports hDe hD'' hx hdis ∅
    rcases hrel with ⟨x₁, e1, rfl⟩ | ⟨t, _, _, _, _, _, e1, -⟩
    · obtain rfl := Sum.inl.inj e1
      exact hQ D₂ D' _ (hpi.unfold.exit D₂ x h' hx') (hpart hp hx)
    · cases e1
  · -- a thread node
    have hown := ((hsafe.segEnd hx).2 t rfl).unfold
    obtain ⟨k, v, κ, ht⟩ := hx.thr_of_cut hsup
    obtain ⟨c₀, De₀, D₀'', hDe₀, hD₀'', hp₀'', hdis₀, hteq₀, hpi₀⟩ := hall D'
    obtain ⟨B₀, B₀', D₂₀, e₀', -, -, -, hx₀', hrel₀⟩ :=
      hteq₀.proof_segEnd hE hI hW hP hsup hpi₀.supports hDe₀ hD₀'' hx hdis₀ ∅
    obtain ⟨t₀', κ₀', rfl, ht₀', -⟩ := EndRel.proof_of_node hrel₀ ht
    have hn₀ := hpi₀.unfold.node D₂₀ t₀' h' hx₀'
    refine ⟨fun a κ₁ e => ?_, ?_⟩
    · rw [ht] at e
      obtain rfl := Tree.node_act_inj e
      exact hn₀.1 _ κ₀' ht₀'
    have hF₀ := hn₀.2
    rw [ht₀'] at hF₀
    rw [ht] at hown ⊢
    refine SafeDF.proof_of_gives hown (fun hk => ?_) fun r m G' p' hg => Or.inl ?_
    · subst hk
      exact hSp D₂₀ D' _ (hF₀.stop κ₀' rfl) (hpart hp hx)
    obtain ⟨hs₁, hp₁, hL₁⟩ := hown.gives hW hsemL (hpart hp hx) hL hg
    refine ⟨hs₁.weaken subset_rfl (fun _ _ _ _ _ => Set.mem_univ _)
      (fun _ _ _ _ _ => Set.mem_univ _), hp₁, hL₁, ?_, ?_, fun F₁ => ?_⟩
    · cases m with
      | main => exact hQ
      | child Qf => exact fun _ _ _ hy _ => hy
    · cases m with
      | main => exact hSp
      | child Qf => exact fun _ _ _ hy _ => hy
    obtain ⟨c', De, D'', hDe, hD'', hp'', hdis, hteq, hpi⟩ := hall (D' ∪ G' ∪ F₁)
    obtain ⟨B, B', D₂, e', hB, hdB, hD₂, hx', hrel⟩ :=
      hteq.proof_segEnd hE hI hW hP hsup hpi.supports hDe hD'' hx
        (hdis.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)) (G' ∪ F₁)
    obtain ⟨t', κ', rfl, ht', hnr⟩ := EndRel.proof_of_node hrel ht
    have hF' := (hpi.unfold.node D₂ t' h' hx').2
    rw [ht'] at hF'
    obtain ⟨G₂', hg₂, hG₂, hG₂'⟩ := Gives.proof_change_le hg (G₂ := De ∪ (B ∪ B'))
      (fin_dis₁ hx.subset hB hdis hdB)
    obtain ⟨G₃, hg₃, -, hG₃'⟩ := Gives.proof_change_le hg (G₂ := D₂)
      (fin_dis₂ hx.subset hB hdis hdB hD₂)
    obtain ⟨hpi', hp₃, -⟩ := hF'.gives hW hsemL (hpart hp'' hx') hL hg₃
    exact ⟨κ' r, G₂' ∪ G', G₃, Finset.subset_union_right, fin_sub₃ hD₂ hG₃' hG₂, hp₃,
      fin_dis₃ hx.subset hB (Gives.subset hg) hdis hdB hG₂',
      (hnr r m G₂' p' hg₂).weaken Finset.subset_union_left (fun _ _ _ _ _ => Set.mem_univ _)
        (fun _ _ _ _ _ => Set.mem_univ _), hpi'⟩

end Machine

end SSA

module

public import Silmaril.SSA.Krishnaswami.Thread.World.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/World.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section Alg

variable {L : Type*} [SepAlg L]

theorem proof_give_take {pg p₀ pi e z tk z' : L} (h1 : Join pg p₀ pi) (h2 : Join pi e z)
    (h3 : Join z tk z') : ∃ p' e', Join p₀ tk p' ∧ Join e pg e' ∧ Join p' e' z' := by
  obtain ⟨x₁, hx₁, h4⟩ := join_assoc h1 h2
  obtain ⟨x₂, hx₂, h5⟩ := join_assoc h4 h3
  obtain ⟨p', hp', h6⟩ := join_xchg hx₁ hx₂
  obtain ⟨e', he', h7⟩ := join_assoc h6 (join_comm h5)
  exact ⟨p', e', hp', he', h7⟩

theorem proof_drop_tok {p₀ tk pi e z zm : L} (h1 : Join p₀ tk pi) (h2 : Join pi e z)
    (h3 : Join zm tk z) : Join p₀ e zm := by
  obtain ⟨x, hx, h4⟩ := join_xchg h1 h2
  obtain rfl := join_cancel h4 h3
  exact hx

theorem proof_env_take {r xL e rl xLm : L} (h1 : Join r xL e) (h2 : Join rl xLm xL) :
    ∃ e', Join r xLm e' ∧ Join rl e' e := by
  obtain ⟨y, hy, h3⟩ := join_assoc h2 (join_comm h1)
  exact ⟨y, join_comm hy, h3⟩

end Alg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

theorem proof_safe_node₀ {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {a : S.Act}
    {κ : S.R a → Tree S.R X} {D : Finset 𝔸} {h : W} {Q : Finset 𝔸 → Set (X × W)}
    (hs : Supports (↑D : Set 𝔸) (Tree.node a κ))
    (H : ∀ g w, Join h g w → M.step a w ≠ none ∧ ∀ B b w', M.ActStep a w B b w' → Disjoint B D →
      ∃ h', Join h' g w' ∧ M.Safe {emp} (D ∪ supp w ∪ supp (b, w')) (κ b) h' Q) :
    M.Safe {emp} D (Tree.node a κ) h Q := by
  refine ⟨fun D' c' h' => M.Safe {emp} D' c' h' Q ∨ (D' = D ∧ c' = Tree.node a κ ∧ h' = h),
    Or.inr ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro D' c' h' (hsafe | ⟨rfl, rfl, rfl⟩)
  · exact hsafe.unfold.mono fun _ _ _ h => Or.inl h
  · refine ⟨hs, fun x e => (Tree.ret_ne_node x a κ e.symm).elim, fun s hs' g w hsI hj hg => ?_⟩
    obtain rfl : s = emp := Set.mem_singleton_iff.1 hsI
    obtain rfl : h' = hs' := join_func (join_emp h') hj
    obtain ⟨hnf, hst⟩ := H g w hg
    refine ⟨fun a' κ' e => ?_, fun B N c' w' hstep hd => ?_⟩
    · obtain rfl := Tree.node_act_inj e
      exact hnf
    · obtain ⟨a', κ', O, b, e, hO, hmem, hsub, -, hdis, rfl, rfl⟩ := hstep
      obtain rfl := Tree.node_act_inj e
      obtain rfl := Tree.node_inj e
      obtain ⟨h'', hj'', hsafe⟩ := hst B b w' ⟨O, hO, hmem, hsub, hdis⟩ hd
      exact ⟨h'', emp, h'', rfl, join_emp h'', hj'', Or.inl hsafe⟩

end Machine

variable {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_postQ_mono (tot : Prop) (𝒬 : Set (X × Part 𝔸 W Fml)) (i : Thr 𝔸) : MonoD (postQ tot 𝒬 i) := by
  cases i <;> exact fun _ => monotone_const

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_postS_mono (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (Qa : 𝔸 → Fml) (i : Thr 𝔸) :
    MonoD (postS tot sem Qa i) := by
  cases i <;> exact fun _ => monotone_const

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_postS_update (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (Qa : 𝔸 → Fml) {a : 𝔸} (Q : Fml)
    {j : Thr 𝔸} (h : j ≠ Sum.inl a) :
    postS tot sem (Function.update Qa a Q) j = postS tot sem Qa j := by
  cases j with
  | inl b =>
    have hb : b ≠ a := fun e => h (by rw [e])
    show stopPost tot sem (Function.update Qa a Q b) = stopPost tot sem (Qa b)
    rw [Function.update_of_ne hb]
  | inr u => rfl

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_thrLvl_update (lvl : Fml → ℕ) (Qa : 𝔸 → Fml) {a : 𝔸} (Q : Fml) {j : Thr 𝔸}
    (h : j ≠ Sum.inl a) : thrLvl lvl (Function.update Qa a Q) j = thrLvl lvl Qa j := by
  cases j with
  | inl b =>
    have hb : b ≠ a := fun e => h (by rw [e])
    show ((lvl (Function.update Qa a Q b) : ℕ) : WithTop ℕ) = (lvl (Qa b) : ℕ)
    rw [Function.update_of_ne hb]
  | inr u => rfl

namespace Machine

variable (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ)
  {ρ : Type*} (Sf : ρ → SafeRel 𝔸 S W Fml X) (lt : ρ → ρ → Prop)

variable {M : Machine 𝔸 S W} {tot sem lvl Sf lt} {𝒬 : Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸} {σ : St 𝔸 S X}
  {k : W} {Qa Rl : 𝔸 → Fml} {P : Thr 𝔸 → Part 𝔸 W Fml} {Rp : 𝔸 → Part 𝔸 W Fml}
  {xT xL : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {Rk : Thr 𝔸 → ρ} {Ob : Thr 𝔸 → Finset ℕ} {μ : Multiset ρ}

theorem Stages.proof_supports (hSt : M.Stages tot sem lvl Sf lt) {r : ρ} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (h : Sf r Q Sp D c p m O) : Supports (↑D : Set 𝔸) c := by
  obtain ⟨_, -, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ h
  exact hF.sup

theorem GoodAt.proof_supports (hSt : M.Stages tot sem lvl Sf lt)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) :
    Supports (↑D : Set 𝔸) σ :=
  St.supports_of (hSt.proof_supports (hG.safe Thr.main _ (St.tree_main σ)))
    (fun a e he => hSt.proof_supports (hG.safe (Sum.inl a) e.1.1 (by rw [St.tree_inl, he]; rfl)))
    hG.thrD hG.lkD

theorem GoodPool.proof_supports (hSt : M.Stages tot sem lvl Sf lt)
    (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k) : Supports (↑D : Set 𝔸) σ := by
  obtain ⟨Qa, Rl, P, Rp, xT, xL, τ, Rk, Ob, hG, -⟩ := hG
  exact hG.proof_supports hSt

theorem GoodAt.proof_mono (hSt : M.Stages tot sem lvl Sf lt)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) (hD : D ⊆ D') :
    GoodAt tot sem lvl Sf 𝒬 D' σ k Qa Rl P Rp xT xL τ Rk Ob :=
  { hG with
    safe := fun i t ht => hSt.mono _ _ _ _ _ _ _ _ _ (proof_postQ_mono tot 𝒬 i) (proof_postS_mono tot sem Qa i)
      (hG.safe i t ht) hD
    thrD := hG.thrD.trans hD
    lkD := hG.lkD.trans hD
    kD := hG.kD.trans hD
    tokD := hG.tokD.trans hD }

theorem GoodAt.proof_safe_step (hSt : M.Stages tot sem lvl Sf lt)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) (hD : D ⊆ D') {i : Thr 𝔸}
    (hi : i ∈ σ.threads) {t : Tree (thrSig 𝔸 S).R X} {rk' : ρ} {p' : Part 𝔸 W Fml}
    {O' : Finset ℕ}
    (hsafe : Sf rk' (postQ tot 𝒬 i) (postS tot sem Qa i) D' t p' (thrLvl lvl Qa i) O')
    (j : Thr 𝔸) (t' : Tree (thrSig 𝔸 S).R X) (hj : (σ.setTree i t).tree j = some t') :
    Sf (Function.update Rk i rk' j) (postQ tot 𝒬 j) (postS tot sem Qa j) D' t'
      (Function.update P i p' j) (thrLvl lvl Qa j) (Function.update Ob i O' j) := by
  by_cases hji : j = i
  · subst hji
    rw [St.tree_setTree_self hi ⟨_, hSt.proof_supports hsafe⟩] at hj
    obtain rfl := Option.some.inj hj
    simp only [Function.update_self]
    exact hsafe
  · rw [St.tree_setTree_of_ne hji] at hj
    simp only [Function.update_of_ne hji]
    exact hSt.mono _ _ _ _ _ _ _ _ _ (proof_postQ_mono tot 𝒬 j) (proof_postS_mono tot sem Qa j)
      (hG.safe j t' hj) hD

theorem GoodAt.proof_heldInv_step (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob)
    {i : Thr 𝔸} {p' : Part 𝔸 W Fml} {O' : Finset ℕ} (hp : tot → HeldInv lvl p' O') (htot : tot)
    (j : Thr 𝔸) (hj : j ∈ σ.threads) :
    HeldInv lvl (Function.update P i p' j) (Function.update Ob i O' j) := by
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self]
    exact hp htot
  · simp only [Function.update_of_ne hji]
    exact hG.heldInv htot j hj

theorem GoodAt.proof_focus (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸}
    (hi : i ∈ σ.threads) :
    ∃ r e, BigJoin P (σ.threads.erase i) r ∧ Join r xL e ∧ Join (P i) e (k, τ) := by
  obtain ⟨r, hr, hj⟩ := hG.threads.take hi
  obtain ⟨e, he, hj'⟩ := join_assoc hj hG.whole
  exact ⟨r, e, hr, he, hj'⟩

theorem proof_rebuild {T : Finset (Thr 𝔸)} {i : Thr 𝔸} {r xL' e' p' z' : Part 𝔸 W Fml}
    (hi : i ∈ T) (hr : BigJoin P (T.erase i) r) (he : Join r xL' e') (hj : Join p' e' z') :
    ∃ xT', BigJoin (Function.update P i p') T xT' ∧ Join xT' xL' z' := by
  obtain ⟨xT', h1, h2⟩ := join_assoc' hj he
  exact ⟨xT', BigJoin.replace hi hr h1, h2⟩

theorem GoodAt.proof_supp_thread (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) :
    supp (P i) ⊆ D := by
  have h1 := BigJoin.supp_le (part_W1 hW1) hG.threads hi
  have h2 := part_W1 (Fml := Fml) hW1 _ _ _ hG.whole
  rw [supp_prod] at h2
  intro x hx
  have : x ∈ supp k ∪ supp τ := by
    rw [h2]
    exact Finset.mem_union_left _ (h1 hx)
  rcases Finset.mem_union.1 this with h | h
  · exact hG.kD h
  · exact hG.tokD h

theorem GoodAt.proof_supp_lock (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {ℓ : 𝔸} (hl : ℓ ∈ σ.lk.dom) :
    supp (Rp ℓ) ⊆ D := by
  have h1 := BigJoin.supp_le (part_W1 hW1) hG.locks hl
  have h2 := part_W1 (Fml := Fml) hW1 _ _ _ hG.whole
  rw [supp_prod] at h2
  intro x hx
  have : x ∈ supp k ∪ supp τ := by
    rw [h2]
    exact Finset.mem_union_right _ (h1 hx)
  rcases Finset.mem_union.1 this with h | h
  · exact hG.kD h
  · exact hG.tokD h

theorem proof_good_leaf (hSt : M.Stages tot sem lvl Sf lt) {σ' : St 𝔸 S X} {k' : W}
    (hG : ∃ μ', Relation.TransGen (Relation.CutExpand lt) μ' μ ∧
      GoodPool tot sem lvl Sf 𝒬 μ' D σ' k') :
    M.withSched.Safe {emp} D
      (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X)) k'
      (turnPost tot sem lvl Sf lt 𝒬 μ) := by
  refine safe_ret (fun π hπ => ?_) hG
  obtain ⟨μ', -, hG⟩ := hG
  rw [Tree.smul_ret]
  show Tree.ret (Sum.inr (π • σ')) = _
  rw [hG.proof_supports hSt π hπ]

theorem GoodAt.proof_supports_step (hSt : M.Stages tot sem lvl Sf lt)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸}
    (hi : i ∈ σ.threads) :
    Supports (↑D : Set 𝔸) ((SSA.step σ i).bind fun σ' =>
      (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) := by
  intro π hπ
  have hi' : π • i = i := by
    cases i with
    | inl a =>
      show (Sum.inl (π a) : Thr 𝔸) = Sum.inl a
      rw [hπ a (Finset.mem_coe.2 (hG.thrD (St.inl_mem_threads.1 hi)))]
    | inr u => rfl
  rw [Tree.smul_bind, smul_step, hG.proof_supports hSt π hπ, hi']
  congr 1
  funext σ'
  rw [Tree.smul_ret]
  show Tree.ret (Sum.inr (π • π⁻¹ • σ')) = _
  rw [smul_inv_smul]

theorem GoodAt.proof_step_base (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {k₀ : S.Kind} {v : S.Arg k₀} {κ : (thrSig 𝔸 S).R ⟨.inl k₀, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inl k₀, v⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) := by
  have hsupp := hG.proof_supports_step hSt hi
  rw [step_node ht, stepNode_base, Tree.bind_node] at hsupp ⊢
  obtain ⟨r, e, hr, hre, hie⟩ := hG.proof_focus hi
  obtain ⟨rk', hrk, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe i _ ht)
  have hcl := hF.base k₀ v κ rfl
  refine proof_safe_node₀ hsupp fun g w hj => ?_
  obtain ⟨g', hg', hw⟩ := join_assoc hie.1 hj
  obtain ⟨hnf, -, hst⟩ := hcl g' w hw
  refine ⟨hnf, fun B b w' hstep hd => ?_⟩
  obtain ⟨h', hj', hsafe⟩ := hst B b w' hstep hd
  obtain ⟨k', hk', hkg⟩ := join_assoc' hj' hg'
  refine ⟨k', hkg, ?_⟩
  rw [Tree.ret_bind]
  apply proof_good_leaf hSt
  obtain ⟨xT', hxT', hwhole⟩ :=
    proof_rebuild (p' := ((h', (P i).2) : Part 𝔸 W Fml)) (z' := ((k', τ) : Part 𝔸 W Fml)) hi hr hre
      ⟨hk', hie.2⟩
  have hD : D ⊆ D ∪ supp w ∪ supp (b, w') :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨_, ?_, Qa, Rl, Function.update P i ((h', (P i).2) : Part 𝔸 W Fml), Rp, xT', xL, τ, Function.update Rk i rk',
    Function.update Ob i (Ob i), ?_, rfl⟩
  · rw [St.threads_setTree]
    exact Relation.TransGen.single (cutExpand_update lt Rk σ.threads hi hrk)
  exact
    { threads := by rw [St.threads_setTree]; exact hxT'
      locks := by rw [St.lk_setTree]; exact hG.locks
      whole := hwhole
      hdls := fun a => by rw [St.mode_setTree]; exact hG.hdls a
      cells := fun ℓ => by rw [St.lk_setTree]; exact hG.cells ℓ
      safe := fun j t' hj' => hG.proof_safe_step hSt hD hi hsafe j t' hj'
      det := fun a ha => hG.det a (by rwa [St.mode_setTree] at ha)
      free := fun ℓ hl => hG.free ℓ (by rwa [St.lk_setTree] at hl)
      held := fun ℓ hl => hG.held ℓ (by rwa [St.lk_setTree] at hl)
      heldInv := fun htot j hjm => hG.proof_heldInv_step (fun htot => HeldInv.of_le (p' := ((h', (P i).2) : Part 𝔸 W Fml)) (HeldLe.of_tok_eq rfl)
          (hG.heldInv htot i hi)) htot j
        (by rwa [St.threads_setTree] at hjm)
      lockNoHeld := hG.lockNoHeld
      thrD := by rw [St.thr_dom_setTree]; exact hG.thrD.trans hD
      lkD := by rw [St.lk_setTree]; exact hG.lkD.trans hD
      kD := fun x hx => by
        have h1 : x ∈ supp w' := by
          rw [hW1 _ _ _ hkg]
          exact Finset.mem_union_left _ hx
        refine Finset.mem_union_right _ ?_
        rw [supp_prod]
        exact Finset.mem_union_right _ h1
      tokD := hG.tokD.trans hD }

omit [Infinite 𝔸] in
theorem proof_tree_of_mode {a : 𝔸} {m : ThrMode} (h : σ.mode a = some m) :
    ∃ t, σ.tree (Sum.inl a) = some t := by
  rw [St.tree_inl]
  unfold St.mode at h
  cases hv : σ.thr.val a with
  | none => rw [hv] at h; cases h
  | some e => exact ⟨_, rfl⟩

theorem GoodAt.proof_hdl_of_sub (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {a : 𝔸} {Q : Fml}
    (h : Sub (hdl W a Q) ((k, τ) : Part 𝔸 W Fml)) :
    σ.mode a = some ThrMode.joinable ∧ Qa a = Q := by
  have e : τ.1.val a = some ⟨Q⟩ := hdl_sub h
  rw [hG.hdls a] at e
  split_ifs at e with hm
  exact ⟨hm, congrArg Excl.val (Option.some.inj e)⟩

theorem GoodAt.proof_cell_of_sub (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {ℓ : 𝔸}
    {c : LCell Fml} (h : Sub (cell W ℓ c) ((k, τ) : Part 𝔸 W Fml)) :
    ∃ s, σ.lk.val ℓ = some s ∧ c.fml = Rl ℓ ∧ (c.held = true → s = LockSt.held) ∧
      τ.2.1.val ℓ = some (LCell.full (decide (s = LockSt.held)) (Rl ℓ)) := by
  obtain ⟨cz, e, -⟩ := cell_sub h
  have e' : τ.2.1.val ℓ = some cz := e
  rw [hG.cells ℓ] at e'
  cases hs : σ.lk.val ℓ with
  | none => rw [hs] at e'; cases e'
  | some s =>
    have hz : τ.2.1.val ℓ = some (LCell.full (decide (s = LockSt.held)) (Rl ℓ)) := by
      rw [hG.cells ℓ, hs]
      rfl
    obtain ⟨h1, h2⟩ := cell_sub_full h hz
    exact ⟨s, rfl, h1, fun hh => of_decide_eq_true (h2 hh), hz⟩

theorem proof_supp_tok_add (hW1 : NomSepAlg.W1 𝔸 W) {k k' : W} {τ τ' : Tok 𝔸 Fml}
    {tk : Part 𝔸 W Fml} {D : Finset 𝔸} (h : Join ((k, τ) : Part 𝔸 W Fml) tk (k', τ'))
    (hk : supp k ⊆ D) (hτ : supp τ ⊆ D) (htk : supp tk ⊆ D) : supp τ' ⊆ D := by
  have h1 := part_W1 hW1 _ _ _ h
  rw [supp_prod k τ, supp_prod k' τ'] at h1
  intro x hx
  have h2 : x ∈ supp k' ∪ supp τ' := Finset.mem_union_right _ hx
  rw [h1] at h2
  rcases Finset.mem_union.1 h2 with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact hk h
    · exact hτ h
  · exact htk h

theorem proof_supp_tok_drop (hW1 : NomSepAlg.W1 𝔸 W) {k k' : W} {τ τ' : Tok 𝔸 Fml}
    {tk : Part 𝔸 W Fml} {D : Finset 𝔸} (h : Join ((k', τ') : Part 𝔸 W Fml) tk (k, τ))
    (hk : supp k ⊆ D) (hτ : supp τ ⊆ D) : supp τ' ⊆ D := by
  have h1 := part_W1 hW1 _ _ _ h
  rw [supp_prod k τ, supp_prod k' τ'] at h1
  intro x hx
  have h2 : x ∈ supp k ∪ supp τ := by
    rw [h1]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  rcases Finset.mem_union.1 h2 with h | h
  · exact hk h
  · exact hτ h

theorem proof_supp_tok_flip (hW1 : NomSepAlg.W1 𝔸 W) {k k' : W} {τ τ' : Tok 𝔸 Fml}
    {e tk tk' : Part 𝔸 W Fml} {D : Finset 𝔸} (h : Join e tk ((k, τ) : Part 𝔸 W Fml))
    (h' : Join e tk' ((k', τ') : Part 𝔸 W Fml)) (hs : supp (𝔸 := 𝔸) tk' = supp tk)
    (hk : supp k ⊆ D) (hτ : supp τ ⊆ D) : supp τ' ⊆ D := by
  have h1 := part_W1 hW1 _ _ _ h
  have h2 := part_W1 hW1 _ _ _ h'
  rw [hs, ← h1, supp_prod k τ, supp_prod k' τ'] at h2
  intro x hx
  have h3 : x ∈ supp k' ∪ supp τ' := Finset.mem_union_right _ hx
  rw [h2] at h3
  rcases Finset.mem_union.1 h3 with h | h
  · exact hk h
  · exact hτ h

theorem GoodAt.proof_step_join (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) {a₀ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .join, a₀⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .join, a₀⟩ κ))
    (hen : σ.EnabledT (Tree.node ⟨.inr .join, a₀⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) := by
  obtain ⟨r, e, hr, hre, hie⟩ := hG.proof_focus hi
  obtain ⟨rk', hrk, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe i _ ht)
  obtain ⟨Qf, p₀, hj, -, hcl⟩ := hF.join a₀ κ rfl
  have hsub := Sub.trans (Sub.of_join_right hj) (Sub.of_join_left hie)
  obtain ⟨hmode, rfl⟩ := hG.proof_hdl_of_sub hsub
  have hnw : ¬ σ.JoinWait a₀ := St.enabledT_join_iff.1 hen
  obtain ⟨ta, hta⟩ := proof_tree_of_mode hmode
  have hend : Ended ta := by
    by_contra h
    exact hnw (St.joinWait_iff.2 ⟨hmode, ta, hta, h⟩)
  have hready : σ.JoinReady a₀ := St.joinReady_iff.2 ⟨hmode, ta, hta, hend⟩
  have hia : i ≠ Sum.inl a₀ := by
    rintro rfl
    rw [ht] at hta
    obtain rfl := Option.some.inj hta
    exact hen.1 hend
  have ha : Sum.inl a₀ ∈ σ.threads := St.mem_threads.2 ⟨ta, hta⟩
  have hpa : P (Sum.inl a₀) ∈ sem (Qa a₀) ∧ (tot → Ob (Sum.inl a₀) = ∅) := by
    obtain ⟨_, -, hs⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe _ _ hta)
    rcases hend with ⟨x, rfl⟩ | ⟨κ', rfl⟩
    · exact absurd (hs.ret x rfl) (Set.notMem_empty _)
    · exact hs.stop κ' rfl
  have ha' : Sum.inl a₀ ∈ σ.threads.erase i := Finset.mem_erase.2 ⟨fun h => hia h.symm, ha⟩
  obtain ⟨r', hr', hpar⟩ := hr.take ha'
  have hz := join_hdl_erase (W := W) (z := ((k, τ) : Part 𝔸 W Fml)) (hdl_sub hsub)
  have h1 := proof_drop_tok hj hie hz
  obtain ⟨e', he', hpae⟩ := join_assoc hpar hre
  obtain ⟨p', hp', hp'e⟩ := join_assoc' h1 hpae
  have hsafe := hcl _ hpa.1 p' hp'
  rw [Finset.union_eq_left.2 (hG.proof_supp_thread hW1 ha)] at hsafe
  have hi' : i ∈ σ.threads.erase (Sum.inl a₀) := Finset.mem_erase.2 ⟨hia, hi⟩
  rw [Finset.erase_right_comm] at hr'
  obtain ⟨xT', hxT', hwhole⟩ := proof_rebuild hi' hr' he' hp'e
  rw [step_node ht, stepNode_join, retIf_pos hready, Tree.ret_bind]
  apply proof_good_leaf hSt
  refine ⟨_, ?_, Qa, Rl, Function.update P i p', Rp, xT', xL, (τ.1.erase a₀, τ.2), Function.update Rk i rk',
    Function.update Ob i (Ob i), ?_, rfl⟩
  · rw [St.threads_dropThr, St.threads_setTree]
    exact transGen_cutExpand_join lt Rk σ.threads hi ha hia hrk
  exact
    { threads := by rw [St.threads_dropThr, St.threads_setTree]; exact hxT'
      locks := by rw [St.lk_dropThr, St.lk_setTree]; exact hG.locks
      whole := hwhole
      hdls := fun b => by
        show (τ.1.erase a₀).val b = _
        by_cases hb : b = a₀
        · subst hb
          rw [St.mode_dropThr_self, FMap.val_erase_self]
          simp
        · rw [St.mode_dropThr_of_ne hb, St.mode_setTree, FMap.val_erase_of_ne _ hb]
          exact hG.hdls b
      cells := fun ℓ => by rw [St.lk_dropThr, St.lk_setTree]; exact hG.cells ℓ
      safe := fun j t' hj' => by
        have hja : j ≠ Sum.inl a₀ := by
          rintro rfl
          rw [St.tree_dropThr_self] at hj'
          cases hj'
        rw [St.tree_dropThr_of_ne hja] at hj'
        exact hG.proof_safe_step hSt (Finset.Subset.refl D) hi hsafe j t' hj'
      det := fun b hb => by
        have hba : b ≠ a₀ := by
          rintro rfl
          rw [St.mode_dropThr_self] at hb
          cases hb
        rw [St.mode_dropThr_of_ne hba, St.mode_setTree] at hb
        exact hG.det b hb
      free := fun ℓ hl => hG.free ℓ (by rwa [St.lk_dropThr, St.lk_setTree] at hl)
      held := fun ℓ hl => hG.held ℓ (by rwa [St.lk_dropThr, St.lk_setTree] at hl)
      heldInv := fun htot j hjm => hG.proof_heldInv_step (fun htot =>
          HeldInv.of_le ((heldLe_of_join_noHeld hp' (HeldInv.noHeld (lvl := lvl) (by
            have := hG.heldInv htot _ ha
            rwa [hpa.2 htot] at this))).trans (HeldLe.of_join_left hj)) (hG.heldInv htot i hi))
        htot j (Finset.mem_of_mem_erase (by rwa [St.threads_dropThr, St.threads_setTree] at hjm))
      lockNoHeld := hG.lockNoHeld
      thrD := by
        rw [St.thr_dom_dropThr, St.thr_dom_setTree]
        exact (Finset.erase_subset _ _).trans hG.thrD
      lkD := by rw [St.lk_dropThr, St.lk_setTree]; exact hG.lkD
      kD := hG.kD
      tokD := proof_supp_tok_drop hW1 hz hG.kD hG.tokD }

theorem GoodAt.proof_step_detach (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) {a₀ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .detach, a₀⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .detach, a₀⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) := by
  obtain ⟨r, e, hr, hre, hie⟩ := hG.proof_focus hi
  obtain ⟨rk', hrk, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe i _ ht)
  obtain ⟨Qf, p₀, hj, hemp, hsafe⟩ := hF.detach a₀ κ rfl
  have hsub := Sub.trans (Sub.of_join_right hj) (Sub.of_join_left hie)
  obtain ⟨hmode, rfl⟩ := hG.proof_hdl_of_sub hsub
  have hjn : σ.Joinable a₀ := St.joinable_iff.2 hmode
  have hz := join_hdl_erase (W := W) (z := ((k, τ) : Part 𝔸 W Fml)) (hdl_sub hsub)
  have h1 := proof_drop_tok hj hie hz
  obtain ⟨xT', hxT', hwhole⟩ := proof_rebuild hi hr hre h1
  have hdom : a₀ ∈ (σ.setTree i (κ PUnit.unit)).thr.dom := by
    rw [St.thr_dom_setTree]
    exact St.inl_mem_threads.1 (St.mem_threads.2 (proof_tree_of_mode hmode))
  rw [step_node ht, stepNode_detach, retIf_pos hjn, Tree.ret_bind]
  apply proof_good_leaf hSt
  refine ⟨_, ?_, Qa, Rl, Function.update P i p₀, Rp, xT', xL, (τ.1.erase a₀, τ.2), Function.update Rk i rk',
    Function.update Ob i (Ob i), ?_, rfl⟩
  · rw [St.threads_detach, St.threads_setTree]
    exact Relation.TransGen.single (cutExpand_update lt Rk σ.threads hi hrk)
  exact
    { threads := by rw [St.threads_detach, St.threads_setTree]; exact hxT'
      locks := by rw [St.lk_detach, St.lk_setTree]; exact hG.locks
      whole := hwhole
      hdls := fun b => by
        show (τ.1.erase a₀).val b = _
        by_cases hb : b = a₀
        · subst hb
          rw [St.mode_detach_self hdom, FMap.val_erase_self]
          simp
        · rw [St.mode_detach_of_ne hb, St.mode_setTree, FMap.val_erase_of_ne _ hb]
          exact hG.hdls b
      cells := fun ℓ => by rw [St.lk_detach, St.lk_setTree]; exact hG.cells ℓ
      safe := fun j t' hj' => hG.proof_safe_step hSt (Finset.Subset.refl D) hi hsafe j t' (by rwa [St.tree_detach] at hj')
      det := fun b hb => by
        by_cases hba : b = a₀
        · subst hba
          exact hemp
        · rw [St.mode_detach_of_ne hba, St.mode_setTree] at hb
          exact hG.det b hb
      free := fun ℓ hl => hG.free ℓ (by rwa [St.lk_detach, St.lk_setTree] at hl)
      held := fun ℓ hl => hG.held ℓ (by rwa [St.lk_detach, St.lk_setTree] at hl)
      heldInv := fun htot j hjm => hG.proof_heldInv_step (fun htot => HeldInv.of_le (HeldLe.of_join_left hj) (hG.heldInv htot i hi)) htot j
        (by rwa [St.threads_detach, St.threads_setTree] at hjm)
      lockNoHeld := hG.lockNoHeld
      thrD := by rw [St.thr_dom_detach, St.thr_dom_setTree]; exact hG.thrD
      lkD := by rw [St.lk_detach, St.lk_setTree]; exact hG.lkD
      kD := hG.kD
      tokD := proof_supp_tok_drop hW1 hz hG.kD hG.tokD }

theorem GoodAt.proof_step_acquire (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) {ℓ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ))
    (hen : σ.EnabledT (Tree.node ⟨.inr .acquire, ℓ⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) := by
  obtain ⟨r, e, hr, hre, hie⟩ := hG.proof_focus hi
  obtain ⟨rk', hrk, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe i _ ht)
  obtain ⟨cl, p₀, -, hj, hbel, hcl⟩ := hF.acquire ℓ κ rfl
  have hsub := Sub.trans (Sub.of_join_right hj) (Sub.of_join_left hie)
  obtain ⟨s, hs, hfml, -, hτℓ⟩ := hG.proof_cell_of_sub hsub
  have hnh : σ.lk.val ℓ ≠ some LockSt.held := St.enabledT_acquire_iff.1 hen
  obtain rfl : s = LockSt.free := by
    cases s
    · rfl
    · exact (hnh hs).elim
  have hfree : Rp ℓ ∈ sem cl.fml := by rw [hfml]; exact hG.free ℓ hs
  have hldom : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some hs
  obtain ⟨x, hx, hxt⟩ := join_xchg hj hie
  have hflip := cell_flip hxt hτℓ (Or.inr rfl) true
  obtain ⟨p₁, hp₁, hp₁e⟩ := join_xchg hx hflip
  obtain ⟨xLm, hxLm, hrl⟩ := hG.locks.take hldom
  obtain ⟨e', he', hrle⟩ := proof_env_take hre hrl
  obtain ⟨p', hp', hp'e⟩ := join_assoc' hp₁e hrle
  have hsafe := hcl (Rp ℓ) hfree p₁ p' hp₁ hp'
  rw [Finset.union_eq_left.2 (hG.proof_supp_lock hW1 hldom)] at hsafe
  have hL := BigJoin.replace (f := Rp) (y := emp) hldom hxLm (join_comm (join_emp xLm))
  obtain ⟨xT', hxT', hwhole⟩ := proof_rebuild hi hr he' hp'e
  rw [step_node ht, stepNode_acquire, retIf_pos hs, Tree.ret_bind]
  apply proof_good_leaf hSt
  refine ⟨_, ?_, Qa, Rl, Function.update P i p', Function.update Rp ℓ emp, xT', xLm,
    (τ.1, τ.2.1.insert ℓ (LCell.full true (Rl ℓ)), τ.2.2), Function.update Rk i rk',
    Function.update Ob i (insert (lvl cl.fml) (Ob i)), ?_, rfl⟩
  · rw [St.threads_setLock, St.threads_setTree]
    exact Relation.TransGen.single (cutExpand_update lt Rk σ.threads hi hrk)
  exact
    { threads := by rw [St.threads_setLock, St.threads_setTree]; exact hxT'
      locks := by
        rw [St.lk_setLock, St.lk_setTree, FMap.dom_insert, Finset.insert_eq_of_mem hldom]
        exact hL
      whole := hwhole
      hdls := fun b => by rw [St.mode_setLock, St.mode_setTree]; exact hG.hdls b
      cells := fun ℓ' => by
        show (τ.2.1.insert ℓ _).val ℓ' = _
        rw [St.lk_setLock, St.lk_setTree]
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [FMap.val_insert_self, FMap.val_insert_self]
          rfl
        · rw [FMap.val_insert_of_ne _ hl, FMap.val_insert_of_ne _ hl]
          exact hG.cells ℓ'
      safe := fun j t' hj' => hG.proof_safe_step hSt (Finset.Subset.refl D) hi hsafe j t' (by rwa [St.tree_setLock] at hj')
      det := fun b hb => hG.det b (by rwa [St.mode_setLock, St.mode_setTree] at hb)
      free := fun ℓ' hl' => by
        rw [St.lk_setLock, St.lk_setTree] at hl'
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [FMap.val_insert_self] at hl'
          cases hl'
        · rw [FMap.val_insert_of_ne _ hl] at hl'
          rw [Function.update_of_ne hl]
          exact hG.free ℓ' hl'
      held := fun ℓ' hl' => by
        rw [St.lk_setLock, St.lk_setTree] at hl'
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [Function.update_self]
        · rw [FMap.val_insert_of_ne _ hl] at hl'
          rw [Function.update_of_ne hl]
          exact hG.held ℓ' hl'
      heldInv := fun htot j hjm => hG.proof_heldInv_step (fun htot => HeldInv.of_le (heldLe_of_join_noHeld hp' (hG.lockNoHeld htot ℓ))
          (HeldInv.acquire (hG.heldInv htot i hi) hj hp₁ (hbel htot).2)) htot j
        (by rwa [St.threads_setLock, St.threads_setTree] at hjm)
      lockNoHeld := fun htot ℓ' => by
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [Function.update_self]
          exact noHeld_emp
        · rw [Function.update_of_ne hl]
          exact hG.lockNoHeld htot ℓ'
      thrD := by rw [St.thr_setLock, St.thr_dom_setTree]; exact hG.thrD
      lkD := by
        rw [St.lk_setLock, St.lk_setTree, FMap.dom_insert, Finset.insert_eq_of_mem hldom]
        exact hG.lkD
      kD := hG.kD
      tokD := proof_supp_tok_flip hW1 hxt hflip (by rw [supp_cell, supp_cell]; rfl) hG.kD hG.tokD }

theorem GoodAt.proof_step_release (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) {ℓ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) := by
  obtain ⟨r, e, hr, hre, hie⟩ := hG.proof_focus hi
  obtain ⟨rk', hrk, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe i _ ht)
  obtain ⟨cl, p₀, pR, p₁, hheld, hj, hmR, hjR, hnR, hcl⟩ := hF.release ℓ κ rfl
  have hsub := Sub.trans (Sub.of_join_right hj) (Sub.of_join_left hie)
  obtain ⟨s, hs, hfml, hsh, hτℓ⟩ := hG.proof_cell_of_sub hsub
  obtain rfl : s = LockSt.held := hsh hheld
  have hRp := hG.held ℓ hs
  have hldom : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some hs
  obtain ⟨x, hx, hxt⟩ := join_xchg hj hie
  have hflip := cell_flip hxt hτℓ (Or.inl hheld) false
  obtain ⟨p₀', hp₀', hp₀'e⟩ := join_xchg hx hflip
  obtain ⟨p', hp', hpRp'⟩ := join_assoc hjR hp₀'
  obtain ⟨e'', he'', hp'e''⟩ := join_assoc (join_comm hpRp') hp₀'e
  obtain ⟨xL', hxL', hre'⟩ := join_assoc hre (join_comm he'')
  obtain ⟨xLm, hxLm, hrl⟩ := hG.locks.take hldom
  rw [hRp] at hrl
  obtain rfl : xLm = xL := join_func (join_comm (join_emp xLm)) hrl
  have hL := BigJoin.replace (f := Rp) (y := pR) hldom hxLm (join_comm hxL')
  obtain ⟨xT', hxT', hwhole⟩ := proof_rebuild hi hr hre' hp'e''
  have hsafe := hcl p' hp'
  rw [step_node ht, stepNode_release, retIf_pos hs, Tree.ret_bind]
  apply proof_good_leaf hSt
  refine ⟨_, ?_, Qa, Rl, Function.update P i p', Function.update Rp ℓ pR, xT', xL',
    (τ.1, τ.2.1.insert ℓ (LCell.full false (Rl ℓ)), τ.2.2), Function.update Rk i rk',
    Function.update Ob i ((Ob i).erase (lvl cl.fml)), ?_, rfl⟩
  · rw [St.threads_setLock, St.threads_setTree]
    exact Relation.TransGen.single (cutExpand_update lt Rk σ.threads hi hrk)
  exact
    { threads := by rw [St.threads_setLock, St.threads_setTree]; exact hxT'
      locks := by
        rw [St.lk_setLock, St.lk_setTree, FMap.dom_insert, Finset.insert_eq_of_mem hldom]
        exact hL
      whole := hwhole
      hdls := fun b => by rw [St.mode_setLock, St.mode_setTree]; exact hG.hdls b
      cells := fun ℓ' => by
        show (τ.2.1.insert ℓ _).val ℓ' = _
        rw [St.lk_setLock, St.lk_setTree]
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [FMap.val_insert_self, FMap.val_insert_self]
          rfl
        · rw [FMap.val_insert_of_ne _ hl, FMap.val_insert_of_ne _ hl]
          exact hG.cells ℓ'
      safe := fun j t' hj' => hG.proof_safe_step hSt (Finset.Subset.refl D) hi hsafe j t' (by rwa [St.tree_setLock] at hj')
      det := fun b hb => hG.det b (by rwa [St.mode_setLock, St.mode_setTree] at hb)
      free := fun ℓ' hl' => by
        rw [St.lk_setLock, St.lk_setTree] at hl'
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [Function.update_self, ← hfml]
          exact hmR
        · rw [FMap.val_insert_of_ne _ hl] at hl'
          rw [Function.update_of_ne hl]
          exact hG.free ℓ' hl'
      held := fun ℓ' hl' => by
        rw [St.lk_setLock, St.lk_setTree] at hl'
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [FMap.val_insert_self] at hl'
          cases hl'
        · rw [FMap.val_insert_of_ne _ hl] at hl'
          rw [Function.update_of_ne hl]
          exact hG.held ℓ' hl'
      heldInv := fun htot j hjm => hG.proof_heldInv_step (fun htot => HeldInv.release (hG.heldInv htot i hi) hj hheld ⟨pR, hjR⟩ hp') htot j
        (by rwa [St.threads_setLock, St.threads_setTree] at hjm)
      lockNoHeld := fun htot ℓ' => by
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [Function.update_self]
          exact hnR htot
        · rw [Function.update_of_ne hl]
          exact hG.lockNoHeld htot ℓ'
      thrD := by rw [St.thr_setLock, St.thr_dom_setTree]; exact hG.thrD
      lkD := by
        rw [St.lk_setLock, St.lk_setTree, FMap.dom_insert, Finset.insert_eq_of_mem hldom]
        exact hG.lkD
      kD := hG.kD
      tokD := proof_supp_tok_flip hW1 hxt hflip (by rw [supp_cell, supp_cell]; rfl) hG.kD hG.tokD }

theorem GoodAt.proof_step_destroy (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) {ℓ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) := by
  obtain ⟨r, e, hr, hre, hie⟩ := hG.proof_focus hi
  obtain ⟨rk', hrk, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe i _ ht)
  obtain ⟨Rf, p₀, hj, hcl⟩ := hF.destroy ℓ κ rfl
  have hsub := Sub.trans (Sub.of_join_right hj) (Sub.of_join_left hie)
  have hval : τ.2.1.val ℓ = some (LCell.full false Rf) := cell_full_sub hsub
  obtain ⟨s, hs, hfml, -, hτℓ⟩ := hG.proof_cell_of_sub hsub
  have hfull := Option.some.inj (hval.symm.trans hτℓ)
  obtain rfl : s = LockSt.free := by
    cases s
    · rfl
    · exact (Bool.false_ne_true (congrArg LCell.held hfull)).elim
  have hfree : Rp ℓ ∈ sem Rf := by
    have := hG.free ℓ hs
    rwa [← hfml] at this
  have hldom : ℓ ∈ σ.lk.dom := FMap.mem_dom_of_eq_some hs
  have hz := join_cell_erase (W := W) (z := ((k, τ) : Part 𝔸 W Fml)) hval
  have h1 := proof_drop_tok hj hie hz
  obtain ⟨xLm, hxLm, hrl⟩ := hG.locks.take hldom
  obtain ⟨e', he', hrle⟩ := proof_env_take hre hrl
  obtain ⟨p', hp', hp'e⟩ := join_assoc' h1 hrle
  have hsafe := hcl (Rp ℓ) hfree p' hp'
  rw [Finset.union_eq_left.2 (hG.proof_supp_lock hW1 hldom)] at hsafe
  obtain ⟨xT', hxT', hwhole⟩ := proof_rebuild hi hr he' hp'e
  rw [step_node ht, stepNode_destroy, retIf_pos hs, Tree.ret_bind]
  apply proof_good_leaf hSt
  refine ⟨_, ?_, Qa, Rl, Function.update P i p', Rp, xT', xLm, (τ.1, τ.2.1.erase ℓ, τ.2.2), Function.update Rk i rk',
    Function.update Ob i (Ob i), ?_, rfl⟩
  · rw [St.threads_dropLock, St.threads_setTree]
    exact Relation.TransGen.single (cutExpand_update lt Rk σ.threads hi hrk)
  exact
    { threads := by rw [St.threads_dropLock, St.threads_setTree]; exact hxT'
      locks := by rw [St.lk_dropLock, St.lk_setTree, FMap.dom_erase]; exact hxLm
      whole := hwhole
      hdls := fun b => by rw [St.mode_dropLock, St.mode_setTree]; exact hG.hdls b
      cells := fun ℓ' => by
        show (τ.2.1.erase ℓ).val ℓ' = _
        rw [St.lk_dropLock, St.lk_setTree]
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [FMap.val_erase_self, FMap.val_erase_self]
          rfl
        · rw [FMap.val_erase_of_ne _ hl, FMap.val_erase_of_ne _ hl]
          exact hG.cells ℓ'
      safe := fun j t' hj' => hG.proof_safe_step hSt (Finset.Subset.refl D) hi hsafe j t' (by rwa [St.tree_dropLock] at hj')
      det := fun b hb => hG.det b (by rwa [St.mode_dropLock, St.mode_setTree] at hb)
      free := fun ℓ' hl' => by
        rw [St.lk_dropLock, St.lk_setTree] at hl'
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [FMap.val_erase_self] at hl'
          cases hl'
        · rw [FMap.val_erase_of_ne _ hl] at hl'
          exact hG.free ℓ' hl'
      held := fun ℓ' hl' => by
        rw [St.lk_dropLock, St.lk_setTree] at hl'
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [FMap.val_erase_self] at hl'
          cases hl'
        · rw [FMap.val_erase_of_ne _ hl] at hl'
          exact hG.held ℓ' hl'
      heldInv := fun htot j hjm => hG.proof_heldInv_step (fun htot => HeldInv.of_le ((heldLe_of_join_noHeld hp' (hG.lockNoHeld htot ℓ)).trans
          (HeldLe.of_join_left hj)) (hG.heldInv htot i hi)) htot j
        (by rwa [St.threads_dropLock, St.threads_setTree] at hjm)
      lockNoHeld := hG.lockNoHeld
      thrD := by rw [St.thr_dropLock, St.thr_dom_setTree]; exact hG.thrD
      lkD := by
        rw [St.lk_dropLock, St.lk_setTree, FMap.dom_erase]
        exact (Finset.erase_subset _ _).trans hG.lkD
      kD := hG.kD
      tokD := proof_supp_tok_drop hW1 hz hG.kD hG.tokD }

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_fresh_step {w w' : W} {B : Finset 𝔸} {b : 𝔸}
    (h : M.withSched.ActStep ⟨.inr .fresh, PUnit.unit⟩ w B b w') :
    w' = w ∧ B = {b} ∧ b ∉ supp w := by
  obtain ⟨O, hO, hmem, hsub, hdis⟩ := h
  obtain rfl : newSet w = O := Option.some.inj hO
  exact newSet_mk hmem hsub hdis

theorem proof_safe_fresh {Y : Type u} [Nominal 𝔸 Y]
    {κ : (schedSig 𝔸 S).R ⟨.inr .fresh, PUnit.unit⟩ → Tree (schedSig 𝔸 S).R Y} {k : W}
    {Q : Finset 𝔸 → Set (Y × W)}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fresh, PUnit.unit⟩ : (schedSig 𝔸 S).Act) κ))
    (H : ∀ g w, Join k g w → ∀ a : 𝔸, a ∉ D →
      M.withSched.Safe {emp} (D ∪ supp w ∪ supp (a, w)) (κ a) k Q) :
    M.withSched.Safe {emp} D (Tree.node ⟨.inr .fresh, PUnit.unit⟩ κ) k Q := by
  refine proof_safe_node₀ hs fun g w hj => ⟨?_, fun B b w' hstep hd => ?_⟩
  · show (some (newSet (𝔸 := 𝔸) w) : Option _) ≠ none
    exact Option.some_ne_none _
  · obtain ⟨rfl, rfl, -⟩ := proof_fresh_step hstep
    exact ⟨k, hj, H g w' hj b (Finset.disjoint_singleton_left.1 hd)⟩

theorem GoodAt.proof_step_fork (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) := by
  have hsupp := hG.proof_supports_step hSt hi
  rw [step_node ht, stepNode_fork, Tree.bind_node] at hsupp ⊢
  obtain ⟨r, e, hr, hre, hie⟩ := hG.proof_focus hi
  obtain ⟨rk', hrk, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe i _ ht)
  obtain ⟨Qf, pc, pp, hQf, hj, hnc, hcl⟩ := hF.fork κ rfl
  refine proof_safe_fresh hsupp fun g w _ a haD => ?_
  rw [Tree.ret_bind]
  apply proof_good_leaf hSt
  obtain ⟨hchild, hparent⟩ := hcl a haD
  have hD : D ⊆ D ∪ supp w ∪ supp (a, w) :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have haD' : insert a D ⊆ D ∪ supp w ∪ supp (a, w) := by
    refine Finset.insert_subset (Finset.mem_union_right _ ?_) hD
    rw [supp_prod, supp_name]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self a)
  have hadom : a ∉ τ.1.dom := fun h =>
    haD (hG.tokD (by
      rw [supp_prod]
      exact Finset.mem_union_left _ (FMap.dom_subset_supp _ h)))
  have hz := join_hdl_of_not_mem (W := W) Qf (z := ((k, τ) : Part 𝔸 W Fml)) hadom
  obtain ⟨pp', e', hpp', he', hwh⟩ := proof_give_take hj hie hz
  obtain ⟨r', hr', hre'⟩ := join_xchg hre he'
  have hathr : Sum.inl a ∉ σ.threads := fun h => haD (hG.thrD (St.inl_mem_threads.1 h))
  have hia : i ≠ Sum.inl a := fun h => hathr (h ▸ hi)
  have hr'' := BigJoin.put (f := P) (y := pc) (i := Sum.inl a)
    (fun h => hathr (Finset.mem_of_mem_erase h)) hr (join_comm hr')
  obtain ⟨xT', hx1, hwhole⟩ := join_assoc' hwh hre'
  have hnot : i ∉ insert (Sum.inl a) (σ.threads.erase i) := by
    rw [Finset.mem_insert, Finset.mem_erase]
    rintro (h | ⟨h, -⟩)
    · exact hia h
    · exact h rfl
  have hT := BigJoin.put (i := i) (y := pp') hnot hr'' hx1
  have hset : insert i (insert (Sum.inl a) (σ.threads.erase i)) = insert (Sum.inl a) σ.threads := by
    rw [Finset.insert_comm, Finset.insert_erase hi]
  rw [hset] at hT
  have hsP := hparent pp' hpp'
  refine ⟨_, ?_, Function.update Qa a Qf, Rl,
    Function.update (Function.update P (Sum.inl a) pc) i pp', Rp, xT', xL,
    (τ.1.insert a ⟨Qf⟩, τ.2), Function.update (Function.update Rk (Sum.inl a) rk') i rk',
    Function.update Ob (Sum.inl a) ∅, ?_, rfl⟩
  · rw [St.threads_addThr, St.threads_setTree]
    exact Relation.TransGen.single (cutExpand_fork lt Rk σ.threads hi hathr hrk)
  exact
    { threads := by rw [St.threads_addThr, St.threads_setTree]; exact hT
      locks := by rw [St.lk_addThr, St.lk_setTree]; exact hG.locks
      whole := hwhole
      hdls := fun b => by
        show (τ.1.insert a ⟨Qf⟩).val b = _
        by_cases hb : b = a
        · subst hb
          rw [St.mode_addThr_self, Function.update_self, FMap.val_insert_self]
          simp
        · rw [St.mode_addThr_of_ne hb, St.mode_setTree, Function.update_of_ne hb,
            FMap.val_insert_of_ne _ hb]
          exact hG.hdls b
      cells := fun ℓ => by rw [St.lk_addThr, St.lk_setTree]; exact hG.cells ℓ
      safe := fun j t' hj' => by
        by_cases hja : j = Sum.inl a
        · subst hja
          rw [St.tree_addThr_self _ _ ⟨_, hSt.proof_supports hchild⟩] at hj'
          obtain rfl := Option.some.inj hj'
          have e1 : postS tot sem (Function.update Qa a Qf) (Sum.inl a) = stopPost tot sem Qf := by
            show stopPost tot sem (Function.update Qa a Qf a) = _
            rw [Function.update_self]
          have e2 : thrLvl lvl (Function.update Qa a Qf) (Sum.inl a) = (lvl Qf : WithTop ℕ) := by
            show ((lvl (Function.update Qa a Qf a) : ℕ) : WithTop ℕ) = _
            rw [Function.update_self]
          rw [e1, e2]
          simp only [Function.update_of_ne hia.symm, Function.update_self]
          exact hSt.mono _ _ _ _ _ _ _ _ _ (fun _ => monotone_const) (monoD_stopPost tot sem Qf)
            hchild haD'
        · rw [St.tree_addThr_of_ne hja] at hj'
          rw [proof_postS_update tot sem Qa Qf hja, proof_thrLvl_update lvl Qa Qf hja]
          by_cases hji : j = i
          · subst hji
            rw [St.tree_setTree_self hi ⟨_, hSt.proof_supports hsP⟩] at hj'
            obtain rfl := Option.some.inj hj'
            simp only [Function.update_self, Function.update_of_ne hja]
            exact hSt.mono _ _ _ _ _ _ _ _ _ (proof_postQ_mono tot 𝒬 j) (proof_postS_mono tot sem Qa j) hsP haD'
          · rw [St.tree_setTree_of_ne hji] at hj'
            simp only [Function.update_of_ne hji, Function.update_of_ne hja]
            exact hSt.mono _ _ _ _ _ _ _ _ _ (proof_postQ_mono tot 𝒬 j) (proof_postS_mono tot sem Qa j)
              (hG.safe j t' hj') hD
      det := fun b hb => by
        have hba : b ≠ a := by
          rintro rfl
          rw [St.mode_addThr_self] at hb
          cases hb
        rw [St.mode_addThr_of_ne hba, St.mode_setTree] at hb
        rw [Function.update_of_ne hba]
        exact hG.det b hb
      free := fun ℓ hl => hG.free ℓ (by rwa [St.lk_addThr, St.lk_setTree] at hl)
      held := fun ℓ hl => hG.held ℓ (by rwa [St.lk_addThr, St.lk_setTree] at hl)
      heldInv := fun htot j hjm => by
        rw [St.threads_addThr, St.threads_setTree] at hjm
        by_cases hja : j = Sum.inl a
        · subst hja
          simp only [Function.update_of_ne hia.symm, Function.update_self]
          exact (hnc htot).heldInv
        · by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, Function.update_of_ne hja]
            exact HeldInv.of_le ((heldLe_of_join_noHeld hpp' noHeld_hdl).trans
              (HeldLe.of_join_right hj)) (hG.heldInv htot j hi)
          · simp only [Function.update_of_ne hji, Function.update_of_ne hja]
            exact hG.heldInv htot j ((Finset.mem_insert.1 hjm).resolve_left hja)
      lockNoHeld := hG.lockNoHeld
      thrD := by
        rw [St.thr_dom_addThr, St.thr_dom_setTree]
        exact Finset.insert_subset (haD' (Finset.mem_insert_self a D)) (hG.thrD.trans hD)
      lkD := by rw [St.lk_addThr, St.lk_setTree]; exact hG.lkD.trans hD
      kD := hG.kD.trans hD
      tokD := proof_supp_tok_add hW1 hz (hG.kD.trans hD) (hG.tokD.trans hD) (by
        rw [supp_hdl]
        exact Finset.insert_subset (haD' (Finset.mem_insert_self a D)) (hQf.trans hD)) }

theorem GoodAt.proof_step_newlock (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) := by
  have hsupp := hG.proof_supports_step hSt hi
  rw [step_node ht, stepNode_newlock, Tree.bind_node] at hsupp ⊢
  obtain ⟨r, e, hr, hre, hie⟩ := hG.proof_focus hi
  obtain ⟨rk', hrk, hF⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe i _ ht)
  obtain ⟨Rf, pR, p₀, hRf, hm, hj, hnR, hcl⟩ := hF.newlock κ rfl
  refine proof_safe_fresh hsupp fun g w _ ℓ hlD => ?_
  rw [Tree.ret_bind]
  apply proof_good_leaf hSt
  have hD : D ⊆ D ∪ supp w ∪ supp (ℓ, w) :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hlD' : insert ℓ D ⊆ D ∪ supp w ∪ supp (ℓ, w) := by
    refine Finset.insert_subset (Finset.mem_union_right _ ?_) hD
    rw [supp_prod, supp_name]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self ℓ)
  have hldom : ℓ ∉ τ.2.1.dom := fun h =>
    hlD (hG.tokD (by
      rw [supp_prod, supp_prod]
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (FMap.dom_subset_supp _ h))))
  have hz := join_cell_of_not_mem (W := W) (LCell.full false Rf)
    (z := ((k, τ) : Part 𝔸 W Fml)) hldom
  obtain ⟨p', e', hp', he', hwh⟩ := proof_give_take hj hie hz
  obtain ⟨xL', hxL', hre'⟩ := join_assoc hre he'
  have hllk : ℓ ∉ σ.lk.dom := fun h => hlD (hG.lkD h)
  have hL := BigJoin.put (f := Rp) (y := pR) hllk hG.locks (join_comm hxL')
  obtain ⟨xT', hxT', hwhole⟩ := proof_rebuild hi hr hre' hwh
  have hsafe := hcl ℓ hlD p' hp'
  have hsafe' := hSt.mono _ _ _ _ _ _ _ _ _ (proof_postQ_mono tot 𝒬 i) (proof_postS_mono tot sem Qa i) hsafe hlD'
  refine ⟨_, ?_, Qa, Function.update Rl ℓ Rf, Function.update P i p', Function.update Rp ℓ pR, xT', xL',
    (τ.1, τ.2.1.insert ℓ (LCell.full false Rf), τ.2.2), Function.update Rk i rk',
    Function.update Ob i (Ob i), ?_, rfl⟩
  · rw [St.threads_setLock, St.threads_setTree]
    exact Relation.TransGen.single (cutExpand_update lt Rk σ.threads hi hrk)
  exact
    { threads := by rw [St.threads_setLock, St.threads_setTree]; exact hxT'
      locks := by rw [St.lk_setLock, St.lk_setTree, FMap.dom_insert]; exact hL
      whole := hwhole
      hdls := fun b => by rw [St.mode_setLock, St.mode_setTree]; exact hG.hdls b
      cells := fun ℓ' => by
        show (τ.2.1.insert ℓ _).val ℓ' = _
        rw [St.lk_setLock, St.lk_setTree]
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [FMap.val_insert_self, FMap.val_insert_self, Function.update_self]
          rfl
        · rw [FMap.val_insert_of_ne _ hl, FMap.val_insert_of_ne _ hl, Function.update_of_ne hl]
          exact hG.cells ℓ'
      safe := fun j t' hj' => hG.proof_safe_step hSt hD hi hsafe' j t' (by rwa [St.tree_setLock] at hj')
      det := fun b hb => hG.det b (by rwa [St.mode_setLock, St.mode_setTree] at hb)
      free := fun ℓ' hl' => by
        rw [St.lk_setLock, St.lk_setTree] at hl'
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [Function.update_self, Function.update_self]
          exact hm
        · rw [FMap.val_insert_of_ne _ hl] at hl'
          rw [Function.update_of_ne hl, Function.update_of_ne hl]
          exact hG.free ℓ' hl'
      held := fun ℓ' hl' => by
        rw [St.lk_setLock, St.lk_setTree] at hl'
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [FMap.val_insert_self] at hl'
          cases hl'
        · rw [FMap.val_insert_of_ne _ hl] at hl'
          rw [Function.update_of_ne hl]
          exact hG.held ℓ' hl'
      heldInv := fun htot j hjm => hG.proof_heldInv_step (fun htot => HeldInv.of_le ((heldLe_of_join_noHeld hp' (noHeld_cell_iff.2 rfl)).trans
          (HeldLe.of_join_right hj)) (hG.heldInv htot i hi)) htot j
        (by rwa [St.threads_setLock, St.threads_setTree] at hjm)
      lockNoHeld := fun htot ℓ' => by
        by_cases hl : ℓ' = ℓ
        · subst hl
          rw [Function.update_self]
          exact hnR htot
        · rw [Function.update_of_ne hl]
          exact hG.lockNoHeld htot ℓ'
      thrD := by rw [St.thr_setLock, St.thr_dom_setTree]; exact hG.thrD.trans hD
      lkD := by
        rw [St.lk_setLock, St.lk_setTree, FMap.dom_insert]
        exact Finset.insert_subset (hlD' (Finset.mem_insert_self ℓ D)) (hG.lkD.trans hD)
      kD := hG.kD.trans hD
      tokD := proof_supp_tok_add hW1 hz (hG.kD.trans hD) (hG.tokD.trans hD) (by
        rw [supp_cell]
        exact Finset.insert_subset (hlD' (Finset.mem_insert_self ℓ D)) (hRf.trans hD)) }

theorem GoodAt.proof_step_safe (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸}
    (hen : σ.Enabled i) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) := by
  obtain ⟨t, ht, hent⟩ := hen
  have hi : i ∈ σ.threads := St.mem_threads.2 ⟨t, ht⟩
  rcases thr_cases t with rfl | ⟨x, rfl⟩ | ⟨k₀, v, κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨a, κ, rfl⟩ |
    ⟨a, κ, rfl⟩ | ⟨κ, rfl⟩ | ⟨ℓ, κ, rfl⟩ | ⟨ℓ, κ, rfl⟩ | ⟨ℓ, κ, rfl⟩
  · rw [step_bot ht, Tree.bot_bind]
    exact safe_bot _ _ _ _
  · exact (hent.1 (ended_ret x)).elim
  · exact hG.proof_step_base hSt hW1 hi ht
  · exact hG.proof_step_fork hSt hW1 hi ht
  · exact (hent.1 (ended_stop κ)).elim
  · exact hG.proof_step_join hSt hW1 hi ht hent
  · exact hG.proof_step_detach hSt hW1 hi ht
  · exact hG.proof_step_newlock hSt hW1 hi ht
  · exact hG.proof_step_acquire hSt hW1 hi ht hent
  · exact hG.proof_step_release hSt hW1 hi ht
  · exact hG.proof_step_destroy hSt hW1 hi ht

theorem GoodPool.proof_body_safe (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k) :
    M.withSched.Safe {emp} D (body σ) k (turnPost tot sem lvl Sf lt 𝒬 μ) := by
  have hσ := hG.proof_supports hSt
  obtain ⟨Qa, Rl, P, Rp, xT, xL, τ, Rk, Ob, hG, rfl⟩ := hG
  by_cases hdone : ∃ x, σ.Done x
  · obtain ⟨x, hx⟩ := hdone
    rw [body_done hx]
    obtain ⟨_, -, hmain⟩ := hSt.unfold _ _ _ _ _ _ _ _ (hG.safe Thr.main _ (St.done_iff.1 hx).1)
    have hsx := hmain.sup
    refine safe_ret (fun π hπ => ?_) ?_
    · have := hsx π hπ
      rw [Tree.smul_ret] at this
      rw [Tree.smul_ret]
      show Tree.ret (Sum.inl (π • x)) = _
      rw [Tree.ret_inj this]
    · have hm : (x, P Thr.main) ∈ 𝒬 := (hmain.ret x rfl).1
      obtain ⟨r, e, -, -, hie⟩ := hG.proof_focus (St.main_mem_threads σ)
      exact ⟨(P Thr.main).1, (P Thr.main).2, hm, e.1, join_comm hie.1⟩
  · have hsupp : Supports (↑D : Set 𝔸) (body σ) := fun π hπ => by rw [smul_body, hσ π hπ]
    rw [body_pick hdone] at hsupp ⊢
    refine proof_safe_node₀ hsupp fun g w hj => ⟨?_, fun B b w' hstep hd => ?_⟩
    · show (some (pickSet (𝔸 := 𝔸) ⟨σ.enabled⟩ w) : Option _) ≠ none
      exact Option.some_ne_none _
    · obtain ⟨O, hO, hmem, hsub, -⟩ := hstep
      obtain rfl : pickSet ⟨σ.enabled⟩ w = O := Option.some.inj hO
      obtain ⟨i, hi, heq⟩ := hmem
      obtain ⟨e, rfl⟩ := res_eq_empty heq hsub
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨k, hj,
        (hG.proof_mono hSt (Finset.subset_union_left.trans Finset.subset_union_left)).proof_step_safe hSt hW1
          (St.mem_enabled.1 hi)⟩

theorem GoodPool.proof_run_safe (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k) :
    M.withSched.Safe {emp} D (run σ) k (fun _ => plus 𝒬) :=
  Safe.dagger (c := body) (sc := ∅) (Q := fun _ => plus 𝒬)
    (J := fun D => {y | ∃ μ, GoodPool tot sem lvl Sf 𝒬 μ D y.1 y.2}) (fun π _ σ => smul_body π σ)
    (fun _ _ _ _ _ ⟨_, hm⟩ => (GoodPool.proof_body_safe hSt hW1 hm).conseq fun _ =>
      sumPost_mono _ fun _ ⟨μ', _, h⟩ => ⟨μ', h⟩)
    (Finset.empty_subset D) (fun π hπ => by rw [Tree.smul_ret, hG.proof_supports hSt π hπ]) ⟨μ, hG⟩

theorem proof_goodPool_init (hSt : M.Stages tot sem lvl Sf lt) [Nonempty Fml]
    {c : Tree (thrSig 𝔸 S).R X} {h : W} {r₀ : ρ}
    (hs : Sf r₀ (retPost tot 𝒬) (fun _ _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅)
    (hh : supp h ⊆ D) : ∃ μ, GoodPool tot sem lvl Sf 𝒬 μ D (St.init c) h := by
  obtain ⟨Q₀⟩ := ‹Nonempty Fml›
  refine ⟨_, fun _ => Q₀, fun _ => Q₀, fun _ => (h, emp), fun _ => emp, (h, emp), emp, emp,
    fun _ => r₀, fun _ => ∅, ?_, rfl⟩
  exact
    { threads := by rw [St.threads_init]; exact BigJoin.singleton _ _
      locks := by rw [St.lk_init, FMap.dom_empty]; exact BigJoin.empty
      whole := join_emp _
      hdls := fun a => by
        have hm : (St.init c).mode a = none := rfl
        rw [hm]
        rfl
      cells := fun ℓ => rfl
      safe := fun i t ht => by
        cases i with
        | inl a => cases ht
        | inr u =>
          have ht' : (St.init c).tree Thr.main = some t := ht
          rw [St.tree_init_main ⟨_, hSt.proof_supports hs⟩] at ht'
          obtain rfl := Option.some.inj ht'
          exact hs
      det := fun a ha => by cases ha
      free := fun ℓ hl => by cases hl
      held := fun ℓ hl => by cases hl
      heldInv := fun _ _ _ =>
        (NoHeld.of_heldLe (p := (emp : Part 𝔸 W Fml)) (HeldLe.of_tok_eq rfl) noHeld_emp).heldInv
      lockNoHeld := fun _ _ => noHeld_emp
      thrD := by rw [St.thr_init, FMap.dom_empty]; exact Finset.empty_subset _
      lkD := by rw [St.lk_init, FMap.dom_empty]; exact Finset.empty_subset _
      kD := hh
      tokD := by rw [supp_emp]; exact Finset.empty_subset _ }

omit [Infinite 𝔸] in
theorem proof_supports_plus {s : Set 𝔸} (h : Supports s 𝒬) : Supports s (plus 𝒬) :=
  supports_set fun π hπ y hy => by
    obtain ⟨h', τ, hm, r, hr⟩ := hy
    have h1 : π • ((y.1, ((h', τ) : Part 𝔸 W Fml)) : X × Part 𝔸 W Fml) ∈ π • 𝒬 :=
      Set.smul_mem_smul_set hm
    rw [h π hπ] at h1
    exact ⟨π • h', π • τ, h1, π • r, NomSepAlg.join_smul π hr⟩

theorem proof_run_triple (hSt : M.Stages tot sem lvl Sf lt) [Nonempty Fml] (hE : M.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬) {Pre : Set W}
    {c : Tree (thrSig 𝔸 S).R X}
    (H : ∀ h ∈ Pre, ∃ D r₀, supp h ⊆ D ∧
      Sf r₀ (retPost tot 𝒬) (fun _ _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.Triple (run (St.init c)) Pre (plus 𝒬) :=
  Safe.triple₀ (withSched_equivariant hE) (proof_supports_plus h𝒬) fun h hh => by
    obtain ⟨D, r₀, hD, hs⟩ := H h hh
    obtain ⟨μ, hG⟩ := proof_goodPool_init hSt hs hD
    exact ⟨D, hG.proof_run_safe hSt hW1⟩

end Machine

end SSA

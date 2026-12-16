module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawDetach.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

theorem proof_not_mem_of_join_hdl {a : 𝔸} {Q : Fml} {p z : Part 𝔸 W Fml}
    (h : Join p (hdl W a Q) z) : p.2.1.val a = none := by
  have h1 := h.2.1 a
  rw [show (hdl W a Q).2.1.val a = some ⟨Q⟩ from FMap.val_single_self a _] at h1
  cases hpa : p.2.1.val a with
  | none => rfl
  | some x =>
    rw [hpa] at h1
    cases hz : z.2.1.val a with
    | none => rw [hz] at h1; exact h1.elim
    | some y =>
      rw [hz] at h1
      exact (Excl.not_cjoin h1).elim

theorem proof_hdl_none_of_sub {a : 𝔸} {u w : Part 𝔸 W Fml} (h : Sub u w) (hw : w.2.1.val a = none) :
    u.2.1.val a = none := by
  obtain ⟨r, hr⟩ := h
  have hd : w.2.1.dom = r.2.1.dom ∪ u.2.1.dom := FMap.join_dom hr.2.1
  by_contra hu
  exact FMap.not_mem_dom_iff.2 hw (hd ▸ Finset.mem_union_right _ ((u.2.1.hdom a).2 hu))

theorem proof_join_split_hdl {a : 𝔸} {Q : Fml} {u v w w₀ : Part 𝔸 W Fml} (h : Join u v w)
    (hw : Join w₀ (hdl W a Q) w) (hu : u.2.1.val a = none) :
    ∃ v₀, Join v₀ (hdl W a Q) v ∧ Join u v₀ w₀ := by
  have h1 : w.2.1.val a = some ⟨Q⟩ := hdl_sub ⟨w₀, hw⟩
  have h2 : v.2.1.val a = some ⟨Q⟩ := (FMap.join_val_left_none h.2.1 hu).symm.trans h1
  obtain ⟨x, hx, hxw⟩ := join_assoc' h (join_hdl_erase h2)
  obtain rfl := join_cancel hxw hw
  exact ⟨_, join_hdl_erase h2, hx⟩

theorem proof_join_hdl_left {a : 𝔸} {Q : Fml} {y f w w₀ : Part 𝔸 W Fml} (h : Join y f w)
    (hw : Join w₀ (hdl W a Q) w) (hf : f.2.1.val a = none) :
    ∃ y₀, Join y₀ (hdl W a Q) y ∧ Join y₀ f w₀ := by
  obtain ⟨y₀, h1, h2⟩ := proof_join_split_hdl (join_comm h) hw hf
  exact ⟨y₀, h1, join_comm h2⟩

theorem NodeOf.proof_made {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    (h : NodeOf c l B N c') : l.made = B := by
  cases h <;> rfl

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_node_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {k : ThrKind.{u}} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Step M sem σ g s B N σ₁) (hs : σ.pool.val s = some (Tree.node ⟨.inr k, v⟩ κ, p))
    (hk : k ≠ .fork) (hk' : k ≠ .stop) :
    ∃ (l : Lbl 𝔸 W Fml) (x : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩) (T' : Tbl 𝔸 W Fml)
      (p' : Part 𝔸 W Fml),
      (∀ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X,
        NodeOf (Tree.node ⟨.inr k, v⟩ κ') l B N (κ' x)) ∧
      TAct sem σ.toTbl p l T' p' ∧ σ₁ = (σ.withTbl T').setThr s (κ x) p' := by
  cases h with
  | ret ht =>
    exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1).elim
  | base ht _ _ _ _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
  | fork ht _ _ _ _ _ _ _ _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
    exact (hk rfl).elim
  | stop ht _ _ _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
    exact (hk' rfl).elim
  | stopRest ht _ _ _ _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (ht.symm.trans hs))).1
    exact (hk' rfl).elim
  | @join a₁ κ₁ p₁ pq p' T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨.join a₁ pq, PUnit.unit, T', p', fun _ => .join, hact, rfl⟩
  | @detach a₁ κ₁ p₁ p' T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨.detach a₁, PUnit.unit, T', p', fun _ => .detach, hact, rfl⟩
  | @newlock R₁ κ₁ p₁ r p' ℓ T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨.newlock ℓ R₁ r, ℓ, T', p', fun _ => .newlock, hact, rfl⟩
  | @acquire ℓ₁ κ₁ p₁ r p' T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨.acquire ℓ₁ r, PUnit.unit, T', p', fun _ => .acquire, hact, rfl⟩
  | @release ℓ₁ κ₁ p₁ r p' T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨.release ℓ₁ r, PUnit.unit, T', p', fun _ => .release, hact, rfl⟩
  | @destroy ℓ₁ κ₁ p₁ r p' T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨.destroy ℓ₁ r, PUnit.unit, T', p', fun _ => .destroy, hact, rfl⟩

theorem TAct.proof_unframe_hdl {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    {T T₁ : Tbl 𝔸 W Fml} {p p₀ p₁ : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (hLP : ∀ ℓ κ, c = Tree.node ⟨.inr .release, ℓ⟩ κ → LocksPrecise sem p)
    (hs₀ : M.SafeD sem Qr Sp D₀ c p₀) (hn : NodeOf c l B N c') (hact : TAct sem T p l T₁ p₁)
    (hj : Join p₀ (hdl W a Q) p) :
    ∃ p₁', TAct sem T p₀ l T₁ p₁' ∧ Join p₁' (hdl W a Q) p₁ := by
  have hp₀ : p₀.2.1.val a = none := proof_not_mem_of_join_hdl hj
  cases hn with
  | @join b κ pq =>
    obtain ⟨Qf, y₀, hy₀, -⟩ := hs₀.unfold.join b κ rfl
    have hne : b ≠ a := by
      rintro rfl
      exact no_two_hdl hy₀ (join_comm hj)
    obtain ⟨Q', x, hjb, hb, hjb', rfl⟩ := hact.join_inv
    obtain ⟨x₀, h1, h2⟩ := proof_join_hdl_left hjb hj
      (show (hdl W b Q').2.1.val a = none from FMap.val_single_of_ne hne.symm _)
    obtain ⟨p₁', h3, h4⟩ := join_xchg h1 hjb'
    exact ⟨p₁', .join b Q' pq h2 hb h3, h4⟩
  | @detach b κ =>
    obtain ⟨Qf, y₀, hy₀, -⟩ := hs₀.unfold.detach b κ rfl
    have hne : b ≠ a := by
      rintro rfl
      exact no_two_hdl hy₀ (join_comm hj)
    obtain ⟨Q', e, hjb, hQ', hb, he, rfl⟩ := hact.detach_inv
    obtain ⟨x₀, h1, h2⟩ := proof_join_hdl_left hjb hj
      (show (hdl W b Q').2.1.val a = none from FMap.val_single_of_ne hne.symm _)
    exact ⟨x₀, .detach b Q' e h2 hQ' hb he, h1⟩
  | @newlock R κ ℓ pR =>
    obtain ⟨hP, pR₀, x₀', hpR₀, hx₀, -⟩ := hs₀.unfold.newlock R κ rfl
    obtain ⟨x, -, hl, hpR, hjn, hjn', rfl⟩ := hact.newlock_inv
    obtain rfl : pR = pR₀ := hP p pR pR₀ hpR hpR₀ (Sub.of_join_left hjn)
      (Sub.trans (Sub.of_join_left hx₀) (Sub.of_join_left hj))
    have hpRa : pR.2.1.val a = none := proof_hdl_none_of_sub (Sub.of_join_left hx₀) hp₀
    obtain ⟨x₀, h1, h2⟩ := proof_join_split_hdl hjn hj hpRa
    obtain ⟨p₁', h3, h4⟩ := join_xchg h1 hjn'
    exact ⟨p₁', .newlock ℓ R pR hP hl hpR h2 h3, h4⟩
  | @acquire ℓ κ r =>
    obtain ⟨cl, y, y₁, hh, hja, hl, hj₁, hj', rfl⟩ := hact.acquire_inv
    obtain ⟨y₀, h1, h2⟩ := proof_join_hdl_left hja hj rfl
    obtain ⟨y₁₀, h3, h4⟩ := join_xchg h1 hj₁
    obtain ⟨p₁', h5, h6⟩ := join_xchg h4 hj'
    exact ⟨p₁', .acquire ℓ cl r hh h2 hl h3 h5, h6⟩
  | @release ℓ κ pR =>
    obtain ⟨cl₀, y₀', pR₀, y₁₀', -, hjc₀, hpR₀, hjr₀, -⟩ := hs₀.unfold.release ℓ κ rfl
    obtain ⟨cl, y, y₁, hh, hjr, hl, hpR, hj₀, hj', rfl⟩ := hact.release_inv
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hjr)
    have hfml : cl₀.fml = cl.fml :=
      (cell_sub_fml (Sub.trans (Sub.of_join_right hjc₀) (Sub.of_join_left hj)) hcz).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hjr) hcz).1
    rw [hfml] at hpR₀
    have hP : Precise sem cl.fml := by
      rw [← (cell_sub_fml (Sub.of_join_right hjr) hcz).1]
      exact hLP ℓ κ rfl ℓ cz hcz
    obtain rfl : pR = pR₀ := hP p pR pR₀ hpR hpR₀
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hjr))
      (Sub.trans (Sub.of_join_left hjr₀)
        (Sub.trans (Sub.of_join_left hjc₀) (Sub.of_join_left hj)))
    have hpRa : pR.2.1.val a = none :=
      proof_hdl_none_of_sub (Sub.trans (Sub.of_join_left hjr₀) (Sub.of_join_left hjc₀)) hp₀
    obtain ⟨y₀, h1, h2⟩ := proof_join_hdl_left hjr hj rfl
    obtain ⟨y₁₀, h3, h4⟩ := proof_join_split_hdl hj₀ h1 hpRa
    obtain ⟨p₁', h5, h6⟩ := join_xchg h3 hj'
    exact ⟨p₁', .release ℓ cl pR hh h2 hl hpR h4 h5, h6⟩
  | @destroy ℓ κ r =>
    obtain ⟨R, y, hjd, hl, hjd', rfl⟩ := hact.destroy_inv
    obtain ⟨y₀, h1, h2⟩ := proof_join_hdl_left hjd hj rfl
    obtain ⟨p₁', h3, h4⟩ := join_xchg h1 hjd'
    exact ⟨p₁', .destroy ℓ R r h2 hl h3, h4⟩

variable {E : Env 𝔸 W Fml X} {t a : 𝔸} {k : ThrKind.{u}}
  {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_da_mid (hk : k ≠ .fork) (hk' : k ≠ .stop) :
    DAMid (S := S) M sem E t a κ (fun x => detachN a (κ x)) p := by
  intro D D' T tk out rest q Q p₀ u' hD haD hQ hB hj hFv hstep
  cases hstep with
  | @mk _ _ σ₁ _ s B N z hF hs hd =>
    obtain rfl : s = t := one_thr_eq hs.mem_pool
    obtain ⟨l, x, T', p₁, hn, hact, rfl⟩ := hs.proof_node_inv (FMap.val_single_self _ _) hk hk'
    have hma : a ∉ l.made := by
      rw [(hn κ).proof_made]
      exact fun h' => Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
    obtain ⟨T₁, h1, rfl, h3⟩ := hact.thDel_down hma
    -- the whole of the left after its step: it has no handle of `a`
    obtain ⟨zL, hzL, -⟩ := TAct.fitsAt_thr_fst hact (hn κ).plain hF
      (FMap.val_single_self _ _) (κ x)
    rw [one_setThr] at hzL
    have hzn : a ∉ zL.2.1.dom := FMap.not_mem_dom_iff.2 (by
      have h' := hzL.agree.hdls a
      rw [show (Cfg.toTbl _).th.val a = none from FMap.val_erase_self _ _] at h'
      exact h')
    obtain ⟨Er, -, hpE⟩ := Cfg.take_thr hzL.prod (FMap.val_single_self _ _)
    obtain ⟨p₂, hp₂, -⟩ := join_xchg hpE (join_hdl_of_not_mem Q hzn)
    -- the whole of the right
    obtain ⟨z₀, hz₀⟩ := hFv
    obtain ⟨z', hz', e₀, -⟩ := hB.fits_up (c' := Tree.node ⟨.inr k, v⟩ κ) hj (join_emp p₀) hz₀
    obtain rfl : z' = z := hz'.prod.func hF.prod
    -- the right does the node
    have hact1 : TAct sem T p l T₁ p₂ := h1.frame hj hp₂
    have hstep1 := Step.of_nodeOf (M := M) (g := E.part q)
      (σ := (⟨T, FMap.single s (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x), p), tk, out,
        rest⟩ : Cfg 𝔸 S W Fml X)) (FMap.val_single_self _ _)
      (hn fun x => detachN a (κ x)) hact1
    have e1 := EStep.mk (D := D') hz₀ hstep1 (by
      rw [← e₀]
      exact hd.mono_right (Finset.union_subset_union_left hD))
    obtain ⟨z₁, hz₁, e₁, -⟩ := TAct.fitsAt_thr_fst hact1 (hn κ).plain hz₀
      (FMap.val_single_self _ _) (detachN a (κ x))
    rw [one_setThr] at hz₁ e1
    -- the right detaches `a`
    obtain ⟨e₀', he₀', hpe⟩ := hB.entry
    have hact2 : TAct sem T₁ p₂ (.detach a) (T₁.thDel a) p₁ :=
      .detach a Q e₀' hp₂ hQ (h3.trans he₀') hpe
    have hstep2 := Step.detach (M := M) (g := E.part q)
      (σ := (⟨T₁, FMap.single s (detachN a (κ x), p₂), tk, out, rest⟩ : Cfg 𝔸 S W Fml X))
      (FMap.val_single_self _ _) hact2
    have e2 := EStep.mk (D := D' ∪ N ∪ supp z₀.1) hz₁ hstep2 (Finset.disjoint_empty_left _)
    rw [one_setThr] at e2
    refine ⟨_, _, e1, Relation.ReflTransGen.single e2, ?_, ?_⟩
    · rw [one_setThr]
    show D' ∪ N ∪ supp z₀.1 ∪ ∅ ∪ supp z₁.1 ⊆ D ∪ N ∪ supp z'.1
    rw [e₁, ← e₀]
    intro c hc
    simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hc ⊢
    rcases hc with ((h | h) | h) | h
    · exact Or.inl (Or.inl (hD h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inr h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_da_isim (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B)
    (hmid : DAMid (S := S) M sem E t a κ κ' p) :
    (sys M sem E).ISim (sys M sem E) (DARel (S := S) sem E t a κ κ' p) where
  step n u w u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q hD haD =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨p₀, T', rfl, rfl, hact, rfl⟩ := hs.detach_inv (FMap.val_single_self _ _)
        obtain ⟨Q, e, hj, hQ, hth, he, rfl⟩ := hact.detach_inv
        refine Or.inr ⟨1, by decide, ?_⟩
        rw [one_setThr]
        exact DARel.mid (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hQ
          (Behind.of_fit hF (FMap.val_single_self _ _) hj hQ) hj
          ⟨z, (prel_one T s _ _ p tk out rest).fitsAt hF⟩
    | @mid D D' T tk out rest q Q p₀ hD haD hQ hB hj hFv =>
      obtain ⟨w₁, w', h1, h2, h3, h4⟩ := hmid hD haD hQ hB hj hFv hstep
      exact Or.inl ⟨0, w₁, w', h1, h2, DARel.done h4 h3⟩
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, DARel.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD haD =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True)
          (c' := Tree.node ⟨.inr k, v⟩ κ') (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨2, acc, _, hmv, id, DARel.start hsub (hDD haD)⟩
    | @mid D D' T tk out rest q Q p₀ hD haD hQ hB hj hFv =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, hB₁, -, hFv₁, hmv⟩ :=
        EMove.ahead_down hfr hj (join_emp p₀) hD haD hB hFv hmove
      exact ⟨1, acc, _, hmv, id, DARel.mid hsub (hDD haD) hQ hB₁ hj hFv₁⟩
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, DARel.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | start hD haD => exact (one_not_atBot hb).elim
    | mid hD haD hQ hB hj hFv => exact (one_not_atBot hb).elim
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem DARel.proof_same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : DARel sem E t a κ κ' p n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | start hD haD => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | mid hD haD hQ hB hj hFv => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

theorem proof_db_isim {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml}
    (hLP : k = .release → LocksPrecise sem p) (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hj : Join p₀ (hdl W a Q) p) (hQ : ∀ x ∈ sem Q, x = emp)
    (hs₀ : M.SafeD sem Qr Sp D₀ (Tree.node ⟨.inr k, v⟩ κ) p₀) :
    (sys M sem E).ISim (sys M sem E) (DBRel (S := S) sem E t a κ p Q) where
  step n u w u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q hD =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨l, x, T₁, p₁, hn, hact, rfl⟩ := hs.proof_node_inv (FMap.val_single_self _ _) hk hk'
        -- the right detaches `a`
        have hFv : FitsAt sem (⟨T, FMap.single s (detachN a (Tree.node ⟨.inr k, v⟩ κ), p), tk,
            out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q) z :=
          (prel_one T s _ _ p tk out rest).fitsAt hF
        have hB : Behind sem a Q emp T := Behind.of_fit hF (FMap.val_single_self _ _) hj hQ
        obtain ⟨e, -, -, hact1⟩ := hFv.detach (FMap.val_single_self _ _) hj hQ
        have hstep1 := Step.detach (M := M) (g := E.part q) (FMap.val_single_self _ _) hact1
        have e1 := EStep.mk (D := D') hFv hstep1 (Finset.disjoint_empty_left _)
        obtain ⟨z₁, hz₁, e₁, -⟩ := TAct.fitsAt_thr_fst hact1 trivial hFv
          (FMap.val_single_self _ _) (Tree.node ⟨.inr k, v⟩ κ)
        rw [one_setThr] at hz₁ e1
        -- the right does the node, without the handle
        obtain ⟨p₁', h1, h2⟩ := TAct.proof_unframe_hdl (by
          intro ℓ κ' he
          have he' := congrArg (fun x : (thrSigF 𝔸 Fml S).Act => x.kind) (Tree.node_act_inj he)
          exact hLP (Sum.inr.inj he')) hs₀ (hn κ) hact hj
        obtain ⟨hact2, h3⟩ := hB.act_up h1 (join_comm hj) (fun pq' e' => by
          have := (hn κ).plain
          rw [e'] at this
          exact this)
        have hstep2 := Step.of_nodeOf (M := M) (g := E.part q)
          (σ := (⟨T.thDel a, FMap.single s (Tree.node ⟨.inr k, v⟩ κ, p₀), tk, out, rest⟩ :
            Cfg 𝔸 S W Fml X)) (FMap.val_single_self _ _) (hn κ) hact2
        have e2 := EStep.mk (D := D' ∪ ∅ ∪ supp z.1) hz₁ hstep2 (by
          rw [e₁]
          refine hd.mono_right ?_
          intro c hc
          simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hc ⊢
          rcases hc with (h | h) | h
          · exact Or.inl (hD h)
          · exact Or.inr h
          · exact Or.inr h)
        rw [one_setThr] at e2
        refine Or.inl ⟨1, _, _, e1, Relation.ReflTransGen.single e2, ?_⟩
        rw [one_setThr]
        refine DBRel.mid ?_ (hB.of_eq h3) h2
        show D' ∪ ∅ ∪ supp z.1 ∪ N ∪ supp z₁.1 ⊆ D ∪ N ∪ supp z.1
        rw [e₁]
        intro c hc
        simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hc ⊢
        rcases hc with ((h | h) | h) | h
        · exact Or.inl (Or.inl (hD h))
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    | @mid D D' T tk out rest q c p₁ p₁' hD hB hj₁ =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨p', T', rfl, rfl, hact, rfl⟩ := hs.detach_inv (FMap.val_single_self _ _)
        obtain ⟨Q', e, hj', -, -, -, rfl⟩ := hact.detach_inv
        obtain rfl : Q' = Q := Excl.mk.inj (Option.some.inj
          ((hdl_sub (Sub.of_join_right hj')).symm.trans (hdl_sub (Sub.of_join_right hj₁))))
        obtain rfl := join_cancel hj' hj₁
        refine Or.inr ⟨0, by decide, ?_⟩
        rw [one_setThr]
        exact DBRel.done (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) rfl
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, DBRel.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True)
          (c' := detachN a (Tree.node ⟨.inr k, v⟩ κ)) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨2, acc, _, hmv, id, DBRel.start hsub⟩
    | @mid D D' T tk out rest q c p₁ p₁' hD hB hj₁ =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, hB₁, hmv⟩ :=
        EMove.behind_up hj₁ (join_emp p₁') hD hB hmove
      exact ⟨1, acc, _, hmv, id, DBRel.mid hsub hB₁ hj₁⟩
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, DBRel.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | start hD => exact (one_not_atBot hb).elim
    | mid hD hB hj₁ => exact (one_not_atBot hb).elim
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem DBRel.proof_same {Q : Fml} {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : DBRel sem E t a κ p Q n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | start hD => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | mid hD hB hj₁ => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

theorem LeS.proof_detach_past {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    LeS M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p := by
  obtain ⟨Q, p₀, hj, -, -⟩ := hs.unfold.detach a _ rfl
  exact ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o _ hSt _ _ =>
    PoolLe.of_isim (proof_da_isim hSt.env.fresh (proof_da_mid hk hk')) (fun _ _ _ h => h.proof_same)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ)
        (κ' := fun x => detachN a (κ x)) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj)))⟩

theorem LeS.proof_past_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hLP : k = .release → LocksPrecise sem p) (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    LeS M sem Sp D (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x))
      (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p := by
  obtain ⟨Q, p₀, hj, hQ, hs₀⟩ := hs.unfold.detach a _ rfl
  exact ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o _ hSt _ _ =>
    PoolLe.of_isim (proof_db_isim hLP hk hk' hj hQ hs₀) (fun _ _ _ h => h.proof_same)
      (DBRel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))⟩

end Pool

end SSA

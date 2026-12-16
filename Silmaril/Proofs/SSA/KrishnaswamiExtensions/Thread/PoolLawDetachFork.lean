module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetachFork.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawDetachFork.lean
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

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_fork_then_eq (T₀ T₁ T₂ T' : Tbl 𝔸 W Fml) (t b : 𝔸)
    (xU xV : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) (cc c₁ c' : Tree (thrSigF 𝔸 Fml S).R X)
    (pc p₁ p' : Part 𝔸 W Fml) (tk : FMap 𝔸 Fml) (out : FMap 𝔸 (X × Part 𝔸 W Fml))
    (rest : Part 𝔸 W Fml) (Qf : Fml) :
    ((((((⟨T₀, FMap.single t xV, tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr b cc pc).withTbl
      T₁).setThr t c₁ p₁).setTok b Qf).withTbl T').setThr t c' p' =
    ((((⟨T₂, FMap.single t xU, tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr b cc pc).withTbl
      T').setThr t c' p').setTok b Qf := by
  refine congrArg (fun pl => (⟨T', pl, tk.insert b Qf, out, rest⟩ : Cfg 𝔸 S W Fml X))
    (FMap.ext_val (funext fun x => ?_))
  simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.val_insert, FMap.val_single]
  split_ifs <;> rfl

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} {t a : 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_daf_mid : DAMid (S := S) M sem E t a κ (detachK a κ) p := by
  intro D D' T tk out rest q Q p₀ u' hD haD hQ hB hj hFv hstep
  cases hstep with
  | @mk _ _ σ₁ _ s B N z hF hs hd =>
    obtain rfl : s = t := one_thr_eq hs.mem_pool
    obtain ⟨zL, hzL, -⟩ := hs.fitsAt hF
    obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, hP, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
      hs.fork_inv (FMap.val_single_self _ _)
    obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
    obtain rfl := hz₀.func hF.prod
    have hba : b ≠ a := fun e => Finset.disjoint_left.1 hd (Finset.mem_singleton_self b)
      (Finset.mem_union_left _ (e ▸ haD))
    -- the whole of the right
    obtain ⟨zV, hzV⟩ := hFv
    obtain ⟨z', hz', e₀, er⟩ := hB.fits_up (c' := Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) hj
      (join_emp p₀) hzV
    obtain rfl : z' = z₀ := hz'.prod.func hF.prod
    -- the part of the parent of the left composes with the handle of `a`
    have hzn : a ∉ zL.2.1.dom := FMap.not_mem_dom_iff.2 (by
      have h' := hzL.agree.hdls a
      rw [show (Cfg.toTbl _).th.val a = none from
        (FMap.val_insert_of_ne _ hba.symm _).trans (FMap.val_erase_self _ _)] at h'
      exact h')
    obtain ⟨Er, -, hpE⟩ := Cfg.take_thr hzL.prod
      (show (Cfg.pool _).val s = some (κ (Sum.inl b), pp') from FMap.val_insert_self _ _ _)
    obtain ⟨ppV', hpa', -⟩ := join_xchg hpE (join_hdl_of_not_mem Q hzn)
    -- the parts of the right
    obtain ⟨ppV, h1, h2⟩ := join_assoc hjc hj
    obtain ⟨x, hx, hjbV⟩ := join_xchg hjb hpa'
    obtain rfl := join_func h1 hx
    -- the right forks
    have hstep1 := Step.fork (M := M) (g := E.part q)
      (σ := (⟨T, FMap.single s (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ), p), tk, out,
        rest⟩ : Cfg 𝔸 S W Fml X)) (FMap.val_single_self _ _) hP hpc h2 hbp hbo
      (TAct.fork (sem := sem) (T := T) b Qf ((FMap.val_erase_of_ne _ hba).symm.trans hbT) hjbV)
      hzV.prod (by rw [← er]; exact hbz)
    have e1 := EStep.mk (D := D') hzV hstep1 (by
      rw [← e₀]
      exact hd.mono_right (Finset.union_subset_union_left hD))
    obtain ⟨z₁, hz₁, e₁⟩ := hstep1.fitsAt_fst hzV (fun k v κ' p' h' => by
      cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj
        ((FMap.val_single_self _ _).symm.trans h'))).1)
    -- the parent of the right detaches `a`
    obtain ⟨e₀', he₀', hpe⟩ := hB.entry
    have hstep2 := Step.detach (M := M) (g := E.part q) (a := a)
      (σ := ((((⟨T, FMap.single s (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ), p), tk, out,
        rest⟩ : Cfg 𝔸 S W Fml X).setThr b (κ (Sum.inr PUnit.unit)) pc).withTbl
          (T.thIns b (Qf, .running))).setThr s (detachN a (κ (Sum.inl b))) ppV').setTok b Qf)
      (κ := fun _ => κ (Sum.inl b)) (FMap.val_insert_self _ _ _)
      (TAct.detach (sem := sem) (T := T.thIns b (Qf, .running)) a Q e₀' hpa' hQ
        ((FMap.val_insert_of_ne _ hba.symm _).trans he₀') hpe)
    have e2 := EStep.mk (D := D' ∪ {b} ∪ supp zV.1) hz₁ hstep2 (Finset.disjoint_empty_left _)
    refine ⟨_, _, e1, Relation.ReflTransGen.single e2, ?_, ?_⟩
    · show (_, _) = (_, _)
      rw [Tbl.thDel_thIns_comm hba]
      exact congrArg (fun σ => (σ, q)) (proof_fork_then_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    · show D' ∪ {b} ∪ supp zV.1 ∪ ∅ ∪ supp z₁.1 ⊆ D ∪ {b} ∪ supp z'.1
      rw [e₁, e₀]
      intro c hc
      simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hc ⊢
      rcases hc with ((h | h) | h) | h
      · exact Or.inl (Or.inl (hD h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inr h

theorem LeS.proof_detach_fork {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    LeS M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p := by
  obtain ⟨Q, p₀, hj, -, -⟩ := hs.unfold.detach a _ rfl
  exact ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o _ hSt _ _ =>
    PoolLe.of_isim (da_isim hSt.env.fresh proof_daf_mid) (fun _ _ _ h => h.same)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (κ' := detachK a κ)
        (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q)
        (Finset.Subset.refl D₁) (hSt.part (mem_supp_of_hdl hj)))⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_ahR_carries {Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml} :
    CarriesTh (AhR (S := S) (X := X) sem a t Q c p p₀) (fun s => s ≠ t ∧ s ≠ a) a none where
  tbl T h hT := by
    obtain ⟨ht, hap, hB, rfl⟩ := h
    exact ⟨ht, hap, hB.of_eq hT, rfl⟩
  setThr c' p' h hs := by
    obtain @⟨ht, hap, hB, rfl⟩ := h
    rename_i σ s
    refine ⟨(FMap.val_insert_of_ne _ hs.1.symm _).trans ht, fun hm => ?_, hB, ?_⟩
    · rcases Finset.mem_insert.1 hm with e | hm
      · exact (hs.2 e.symm).elim
      · exact hap hm
    · exact congrArg (fun pl => (⟨σ.toTbl.thDel a, pl, σ.tok, σ.out, σ.rest⟩ :
        Cfg 𝔸 S W Fml X)) (fmap_insert_comm σ.pool hs.1.symm _ _)
  dropThr h hs := by
    obtain @⟨ht, hap, hB, rfl⟩ := h
    rename_i σ s
    refine ⟨(FMap.val_erase_of_ne _ hs.1.symm).trans ht,
      fun hm => hap (Finset.mem_of_mem_erase hm), hB, ?_⟩
    exact congrArg (fun pl => (⟨σ.toTbl.thDel a, pl, σ.tok, σ.out, σ.rest⟩ :
      Cfg 𝔸 S W Fml X)) (fmap_erase_insert_comm σ.pool hs.1.symm _)
  putOut x p' h _ := by
    obtain ⟨ht, hap, hB, rfl⟩ := h
    exact ⟨ht, hap, hB, rfl⟩
  setTok Q' h _ := by
    obtain ⟨ht, hap, hB, rfl⟩ := h
    exact ⟨ht, hap, hB, rfl⟩
  dropTok h _ := by
    obtain ⟨ht, hap, hB, rfl⟩ := h
    exact ⟨ht, hap, hB, rfl⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem AhR.proof_fitsAt {Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml}
    {σ τ : Cfg 𝔸 S W Fml X} (h : AhR sem a t Q c p p₀ σ τ) (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp) {g z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    ∃ z', FitsAt sem τ g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 := by
  obtain ⟨ht, -, hB, rfl⟩ := h
  obtain ⟨e₀, he₀, hpe⟩ := hB.entry
  exact TAct.fitsAt_thr_fst (.detach a Q e₀ hj hQ he₀ hpe) trivial hF ht c

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_ahead_isim {Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml}
    (hj : Join p₀ (hdl W a Q) p) (hQ : ∀ x ∈ sem Q, x = emp) :
    (sys M sem E).ISim (sys M sem E) (AheadRel (S := S) sem E t a Q c p p₀) where
  step n u w u' hR hstep := by
    cases hR with
    | @mid D D' σ τ q hD haD hA =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain ⟨z', hz', ez, er⟩ := hA.proof_fitsAt hj hQ hF
        obtain ⟨ht, hap, hB, rfl⟩ := id hA
        by_cases hst : s = t
        · subst hst
          obtain ⟨p', T', rfl, rfl, hact, rfl⟩ := hs.detach_inv ht
          obtain ⟨Q', e, hj', -, -, -, rfl⟩ := hact.detach_inv
          obtain rfl : Q' = Q := Excl.mk.inj (Option.some.inj
            ((hdl_sub (Sub.of_join_right hj')).symm.trans (hdl_sub (Sub.of_join_right hj))))
          obtain rfl := join_cancel hj' hj
          exact Or.inr ⟨0, by decide, AheadRel.done
            (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) rfl⟩
        · have hsp : s ∈ σ.pool.dom := hs.mem_pool
          have hsa : s ≠ a := fun e => hst ((hap (e ▸ hsp)) ▸ e)
          have haB : a ∉ B := fun h' =>
            Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
          have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
          obtain ⟨τ', hstep', hA'⟩ := Step.carry_th (g' := E.part q) proof_ahR_carries hs hA
            ⟨hst, hsa⟩ rfl hsa haB
            (fun c' p' hs' => by
              obtain ⟨y, hy⟩ := bigJoin_join (Cfg.thr_mem_slots.2 hsp) (Cfg.thr_mem_slots.2 htm)
                (fun e => hst (Slot.thr.inj e)) hF.prod
              rw [Cfg.part_thr_of hs', Cfg.part_thr_of ht] at hy
              exact no_hdl_of_join hy hj)
            (FMap.val_insert_of_ne _ hst _) rfl
            (fun z₂ hz₂ => by
              obtain rfl := hz₂.func hF.prod
              exact ⟨z', hz'.prod, ez, fun b _ hb => by rw [er]; exact hb⟩)
            (fun b hb hbp hbo => by
              have hbt : b ≠ t := fun e => hbp (e ▸ htm)
              have hbA : b ≠ a := fun e => haB (by
                rw [hb, e]
                exact Finset.mem_singleton_self a)
              refine ⟨fun hm => ?_, hbo, hbt, hbA⟩
              rcases Finset.mem_insert.1 hm with e | hm
              · exact hbt e
              · exact hbp hm)
            (fun c' p' r' hs' hr => by
              refine ⟨r', hr, (FMap.val_erase_of_ne _ (Ne.symm hst)).trans ht,
                fun hm => hap (Finset.mem_of_mem_erase hm), hB, ?_⟩
              exact congrArg (fun pl => (⟨σ.toTbl.thDel a, pl, σ.tok, σ.out, r'⟩ :
                Cfg 𝔸 S W Fml X)) (fmap_erase_insert_comm σ.pool (Ne.symm hst) _))
          have e1 := EStep.mk (D := D') hz' hstep' (by
            rw [ez]
            exact hd.mono_right (Finset.union_subset_union_left hD))
          refine Or.inl ⟨1, _, _, e1, Relation.ReflTransGen.refl, AheadRel.mid ?_
            (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hA'⟩
          rw [ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @done u w h1 h2 =>
      obtain ⟨w', hw', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl, AheadRel.done hR'.1 hR'.2⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @mid D D' σ τ q hD haD hA =>
      cases hmove with
      | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z', hz', ez, -⟩ := hA.proof_fitsAt hj hQ hF
        obtain ⟨ht, hap, hB, rfl⟩ := id hA
        have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
        obtain ⟨x, hx⟩ := hF.join_env (join_comm (join_emp (E.part q))) ht
        obtain ⟨y, hy, -⟩ := join_xchg (join_comm hj) hx
        have key : ∀ (g g' y : Part 𝔸 W Fml), Join (hdl W a Q) g y → Move sem σ g l σ₁ g' →
            ∃ τ₁, AhR sem a t Q c p p₀ σ₁ τ₁ ∧
              Move sem ((σ.withTbl (σ.toTbl.thDel a)).setThr t c p₀) g l τ₁ g' := by
          intro g g' y hy hmv
          cases hmv with
          | quiet h => exact ⟨_, hA, .quiet h⟩
          | @node _ l₀ T' h hn =>
            obtain ⟨h1, h2⟩ := hB.eact_up h hy
            refine ⟨_, ⟨ht, hap, h2, rfl⟩, .node h1 ?_⟩
            rw [show (Cfg.pool _).dom = insert t σ.pool.dom from rfl,
              Finset.insert_eq_of_mem htm]
            exact hn
          | cont ho hr hj' => exact ⟨_, ⟨ht, hap, hB, rfl⟩, .cont ho hr hj'⟩
        obtain ⟨τ₁, hA₁, hmv'⟩ := key _ _ y hy hmv
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₂', hF₂', -⟩ := hA₁.proof_fitsAt hj hQ hF₂
        refine ⟨1, acc, _, EMove.mk hz' hmE hmv' ⟨z₂', hF₂'⟩ (by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)), id, AheadRel.mid ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hA₁⟩
        rw [ez]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @done u w h1 h2 =>
      obtain ⟨b', w', hw', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', w', hw', hb, AheadRel.done hR'.1 hR'.2⟩
  bot n u w hR hb := by
    cases hR with
    | @mid D D' σ τ q hD haD hA =>
      obtain ⟨ht, -, -, rfl⟩ := hA
      obtain ⟨s, p₁, hs⟩ := hb
      have hst : s ≠ t := by
        rintro rfl
        exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hs.symm.trans ht))).1
      exact ⟨_, Relation.ReflTransGen.refl, s, p₁, (FMap.val_insert_of_ne _ hst _).trans hs⟩
    | @done u w h1 h2 =>
      refine ⟨w, Relation.ReflTransGen.refl, ?_⟩
      show w.2.1.AtBot
      rw [h2]
      exact hb

theorem proof_dfb_isim {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml} (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp)
    (hs₀ : M.SafeD sem Qr Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p₀) :
    (sys M sem E).ISim (sys M sem E) (DFRel (S := S) sem E t a κ p Q) where
  step n u w u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q hD haD =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, hP, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
          hs.fork_inv (FMap.val_single_self _ _)
        obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
        obtain rfl := hz₀.func hF.prod
        have hba : b ≠ a := fun e => Finset.disjoint_left.1 hd (Finset.mem_singleton_self b)
          (Finset.mem_union_left _ (e ▸ haD))
        -- the right detaches `a`
        have hFv : FitsAt sem (⟨T, FMap.single s (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ),
            p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q) z₀ :=
          (prel_one T s _ _ p tk out rest).fitsAt hF
        have hB : Behind sem a Q emp T := Behind.of_fit hF (FMap.val_single_self _ _) hj hQ
        obtain ⟨e, -, -, hact1⟩ := hFv.detach (FMap.val_single_self _ _) hj hQ
        have hstep1 := Step.detach (M := M) (g := E.part q) (FMap.val_single_self _ _) hact1
        have e1 := EStep.mk (D := D') hFv hstep1 (Finset.disjoint_empty_left _)
        obtain ⟨z₁, hz₁, e₁, er⟩ := TAct.fitsAt_thr_fst hact1 trivial hFv
          (FMap.val_single_self _ _) (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
        rw [one_setThr] at hz₁ e1
        -- the part of the child is in the part without the handle
        obtain ⟨-, pc₀, pp₀, hpc₀, hjc₀, -⟩ := hs₀.unfold.fork P Qf κ rfl
        obtain rfl : pc = pc₀ := hP p pc pc₀ hpc hpc₀ (Sub.of_join_left hjc)
          (Sub.trans (Sub.of_join_left hjc₀) (Sub.of_join_left hj))
        obtain ⟨x, hx, hpx⟩ := join_assoc hjc₀ hj
        obtain rfl : x = pp := join_cancel (join_comm hpx) (join_comm hjc)
        obtain ⟨pp₀', hjb₀, hpa'⟩ := join_xchg hx hjb
        -- the right forks
        have hstep2 := Step.fork (M := M) (g := E.part q)
          (σ := (⟨T.thDel a, FMap.single s (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p₀), tk, out,
            rest⟩ : Cfg 𝔸 S W Fml X)) (FMap.val_single_self _ _) hP hpc hjc₀ hbp hbo
          (TAct.fork (sem := sem) (T := T.thDel a) b Qf
            ((FMap.val_erase_of_ne _ hba).trans hbT) hjb₀)
          hz₁.prod (by rw [er]; exact hbz)
        have e2 := EStep.mk (D := D' ∪ ∅ ∪ supp z₀.1) hz₁ hstep2 (by
          rw [e₁]
          refine hd.mono_right ?_
          intro c hc
          simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hc ⊢
          rcases hc with (h | h) | h
          · exact Or.inl (hD h)
          · exact Or.inr h
          · exact Or.inr h)
        refine Or.inl ⟨1, _, _, e1, Relation.ReflTransGen.single e2,
          DFRel.ahead (c := κ (Sum.inl b)) hpa' (AheadRel.mid ?_
            (Finset.mem_union_left _ (Finset.mem_union_left _ haD))
            ⟨FMap.val_insert_self _ _ _, fun hm => ?_,
              hB.of_eq (FMap.val_insert_of_ne _ hba.symm _), ?_⟩)⟩
        · show D' ∪ ∅ ∪ supp z₀.1 ∪ {b} ∪ supp z₁.1 ⊆ D ∪ {b} ∪ supp z₀.1
          rw [e₁]
          intro c hc
          simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hc ⊢
          rcases hc with ((h | h) | h) | h
          · exact Or.inl (Or.inl (hD h))
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · have hm' : a ∈ insert s (insert b ({s} : Finset 𝔸)) := hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
          rcases hm' with h | h | h
          · exact h
          · exact (hba h.symm).elim
          · exact h
        · rw [show (Cfg.toTbl _).thDel a = (T.thDel a).thIns b (Qf, .running) from
            Tbl.thDel_thIns_comm hba _]
          exact (proof_fork_then_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    | @ahead n u w c p₁ p₁' hj₁ hA =>
      rcases (proof_ahead_isim (M := M) hj₁ hQ).step n u w u' hA hstep with
        ⟨m, w₁, w', h1, h2, h3⟩ | ⟨m, hm, h3⟩
      · exact Or.inl ⟨m, w₁, w', h1, h2, DFRel.ahead hj₁ h3⟩
      · exact Or.inr ⟨m, hm, DFRel.ahead hj₁ h3⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD haD =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True)
          (c' := detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨2, acc, _, hmv, id, DFRel.start hsub (hDD haD)⟩
    | @ahead n u w c p₁ p₁' hj₁ hA =>
      obtain ⟨m, b', w', h1, h2, h3⟩ := (proof_ahead_isim (M := M) hj₁ hQ).move n u w acc u' hA hmove
      exact ⟨m, b', w', h1, h2, DFRel.ahead hj₁ h3⟩
  bot n u w hR hb := by
    cases hR with
    | start hD haD => exact (one_not_atBot hb).elim
    | @ahead n u w c p₁ p₁' hj₁ hA => exact (proof_ahead_isim (M := M) hj₁ hQ).bot n u w hA hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem DFRel.proof_same {Q : Fml} {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : DFRel sem E t a κ p Q n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | start hD haD => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | ahead hj₁ hA =>
    cases hA with
    | mid hD haD hA =>
      exact ⟨rfl, fun he => absurd (FMap.mem_dom_of_eq_some hA.1) (by rw [he]; simp)⟩
    | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

theorem LeS.proof_fork_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    LeS M sem Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ))
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p := by
  obtain ⟨Q, p₀, hj, hQ, hs₀⟩ := hs.unfold.detach a _ rfl
  exact ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o _ hSt _ _ =>
    PoolLe.of_isim (proof_dfb_isim hj hQ hs₀) (fun _ _ _ h => h.proof_same)
      (DFRel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj)))⟩

end Pool

end SSA

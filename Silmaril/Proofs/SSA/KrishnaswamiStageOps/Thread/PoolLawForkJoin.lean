module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoin.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkJoin.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

local macro "not_at " ht:ident hs:ident : tactic =>
  `(tactic| first
    | exact (Tree.ret_ne_node _ _ _
        (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1).elim
    | cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1)

theorem TAct.proof_th_stopped {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {a : 𝔸}
    {Q : Fml} {pq : Part 𝔸 W Fml} (h : TAct sem T p l T' p')
    (ha : T.th.val a = some (Q, .stopped pq)) :
    T'.th.val a = some (Q, .stopped pq) ∨ T'.th.val a = none := by
  cases h with
  | fork b Q' hb _ =>
    have hab : a ≠ b := fun e => by
      rw [e, hb] at ha
      cases ha
    refine Or.inl ?_
    show (T.th.insert b _).val a = _
    rw [FMap.val_insert_of_ne _ hab]
    exact ha
  | stop b Q' pq' hb _ _ =>
    have hab : a ≠ b := fun e => by
      rw [e, hb] at ha
      cases (Prod.mk.inj (Option.some.inj ha)).2
    refine Or.inl ?_
    show (T.th.insert b _).val a = _
    rw [FMap.val_insert_of_ne _ hab]
    exact ha
  | join b Q' pq' _ _ _ =>
    by_cases hab : a = b
    · refine Or.inr ?_
      rw [hab]
      exact FMap.val_erase_self _ _
    · refine Or.inl ?_
      show (T.th.erase b).val a = _
      rw [FMap.val_erase_of_ne _ hab]
      exact ha
  | detach b Q' e _ _ _ _ =>
    by_cases hab : a = b
    · refine Or.inr ?_
      rw [hab]
      exact FMap.val_erase_self _ _
    · refine Or.inl ?_
      show (T.th.erase b).val a = _
      rw [FMap.val_erase_of_ne _ hab]
      exact ha
  | _ => exact Or.inl ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_th_stopped {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ')
    (ha : σ.th.val a = some (Q, .stopped pq)) :
    σ'.th.val a = some (Q, .stopped pq) ∨ σ'.th.val a = none := by
  cases h with
  | fork _ _ _ _ _ _ hact _ _ => exact hact.proof_th_stopped ha
  | stop _ _ hth _ =>
    have hab : a ≠ s := fun e => by
      rw [e, hth] at ha
      cases (Prod.mk.inj (Option.some.inj ha)).2
    refine Or.inl ?_
    show (σ.th.insert s _).val a = _
    rw [FMap.val_insert_of_ne _ hab]
    exact ha
  | join _ hact => exact hact.proof_th_stopped ha
  | detach _ hact => exact hact.proof_th_stopped ha
  | newlock _ hact => exact hact.proof_th_stopped ha
  | acquire _ hact => exact hact.proof_th_stopped ha
  | release _ hact => exact hact.proof_th_stopped ha
  | destroy _ hact => exact hact.proof_th_stopped ha
  | _ => exact Or.inl ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_th_stopped {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml} (h : Move sem σ g l σ' g')
    (ha : σ.th.val a = some (Q, .stopped pq)) :
    σ'.th.val a = some (Q, .stopped pq) ∨ σ'.th.val a = none := by
  cases h with
  | quiet _ => exact Or.inl ha
  | node he _ =>
    cases he with
    | fork b Q' hact _ => exact hact.proof_th_stopped ha
    | stop b Q' pq' _ _ hact => exact hact.proof_th_stopped ha
    | gone b Q' pq' _ _ _ => exact Or.inl ha
    | node _ hact => exact hact.proof_th_stopped ha
  | cont _ _ _ => exact Or.inl ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_sys_tr_th_stopped {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {a : 𝔸} {Q : Fml}
    {pq : Part 𝔸 W Fml} (h : (sys M sem E).tr u u')
    (ha : u.2.1.th.val a = some (Q, .stopped pq)) :
    u'.2.1.th.val a = some (Q, .stopped pq) ∨ u'.2.1.th.val a = none := by
  rcases h with hs | ⟨acc, hm⟩
  · cases hs with
    | mk hF hs hd => exact hs.proof_th_stopped ha
  · cases hm with
    | mk hF hmE hmv hfit hd => exact hmv.proof_th_stopped ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem AheadRelD16.proof_stopped_of {t a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml}
    {c₀ c : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {m : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : AheadRelD16 sem E t a Q pq c₀ c p p' m u w)
    (hm : m = 1)
    (ha : u.2.1.th.val a = some (Q, .stopped pq) ∨ u.2.1.th.val a = none) :
    u.2.1.th.val a = some (Q, .stopped pq) := by
  subst hm
  cases h with
  | mid _ _ hA =>
    obtain ⟨-, -, hB, -⟩ := hA
    cases hB with
    | stopped _ hth => exact hth
    | running _ _ hth =>
      rcases ha with e | e
      · cases (Prod.mk.inj (Option.some.inj (e.symm.trans hth))).2
      · cases e.symm.trans hth

section Sim

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem proof_fj_stopped_isim (hc : Tree.ChildStops c) :
    (sys M sem E).ISim (sys M sem E) (FJStoppedRel M sem E t P Q κs c r p) where
  step n u w u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q hD hsafe =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨pc, pp, pp', z₀, b, T', rfl, rfl, hP, hpc, hjc, hbp, hbo, hact, hz₀, hbz, rfl⟩ :=
          hs.fork_inv (FMap.val_single_self _ _)
        obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
        obtain rfl := hz₀.func hF.prod
        have hbt : b ≠ s := fun e => hbp (by
          rw [e]
          exact FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
        have htk : tk.val b = none := by
          cases htk : tk.val b with
          | none => rfl
          | some Q' =>
            obtain ⟨r₁, -, hr₁⟩ := hF.prod.take
              (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htk))
            rw [Cfg.part_tok_of htk] at hr₁
            exact (hbz (FMap.mem_dom_of_eq_some (runTok_sub ⟨r₁, join_comm hr₁⟩))).elim
        exact Or.inr ⟨2, by decide, FJStoppedRel.mid
          (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self b)))
          (FJMid.start hbt hbT htk (FMap.not_mem_dom_iff.1 hbo) hjc hjb) hc hsafe⟩
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
      cases hstep with
      | @mk _ _ τ₁ _ s B N z' hF hs hd =>
        have haB : a ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ haD)
        have hsub : ∀ {z : Part 𝔸 W Fml}, z.1 = z'.1 →
            D' ∪ N ∪ supp z.1 ⊆ D ∪ N ∪ supp z'.1 := fun ez => by
          rw [ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
        have hdis : ∀ {z : Part 𝔸 W Fml}, z.1 = z'.1 → Disjoint B (D' ∪ supp z.1) := fun ez => by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)
        have hdB : Disjoint B D' := hd.mono_right (hD.trans Finset.subset_union_left)
        have haD' : a ∈ D ∪ N ∪ supp z'.1 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ haD)
        by_cases hsa : s = a
        · rw [hsa] at hs
          rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
          · obtain ⟨-, α, κ, -, -, -, -, hxe, -⟩ := hM.step_child hx
              (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ) hF hs haB
            exact (Tree.bot_ne_node _ _ hxe).elim
          · have hta : τ.pool.val a = some (stopN κs, px) := by rw [hM.thr_a, Tree.ret_bind]
            obtain ⟨rfl, rfl, hpx, rfl⟩ := hs.stop_inv hta hM.fj.th_a hM.fj.tok_a
            exact Or.inr ⟨1, by decide, FJStoppedRel.ahead hM.hd (join_comm hM.split)
              (AheadRelD16.mid (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
                haD' ⟨(FMap.val_erase_of_ne _ hM.ne.symm).trans hM.thr_t,
                  fun hm => absurd hm (by
                    show a ∉ (τ.pool.erase a).dom
                    rw [FMap.dom_erase]
                    exact Finset.notMem_erase _ _),
                  .stopped hpx (FMap.val_insert_self _ _ _), (hM.stop_join_eq rfl).symm⟩)
              fun _ => FMap.val_insert_self _ _ _⟩
          · have hnr : ∀ v, Tree.node α κ ≠ Tree.ret v := fun v e =>
              Tree.ret_ne_node _ _ _ e.symm
            by_cases hns : ∀ κ', Tree.node α κ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ'
            · obtain ⟨σ', α', κ', b, px', ps', z, hxe, hFσ, ez, hstepσ, hM'⟩ :=
                hM.step_child hx hnr hns hF hs haB
              have hx' : Tree.ChildStops (κ' b) := (hxe ▸ hx).sub b
              have hsafe' := (hstepσ.safe_selfRev hM.thr_s hFσ hsafe hdB (Tree.bind_ne_ret_of_ne hnr)
                (fun κ₀ e => by
                  obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node hnr e
                  exact hns κ₁ e₁) hM'.thr_s).weaken
                (Finset.subset_union_left (s₂ := supp (𝔸 := 𝔸) z.1)) (fun _ _ _ => subset_rfl)
                (fun _ _ _ => subset_rfl)
              exact Or.inl ⟨2, _, _, EStep.mk hFσ hstepσ (hdis ez), Relation.ReflTransGen.refl,
                FJStoppedRel.mid (hsub ez) haD' hM' hx' hsafe'⟩
            · obtain ⟨κ', e⟩ := not_forall_not.1 hns
              have h1 := hsafe.unfold.stop _ (by rw [e, Tree.bind_node])
              exact absurd h1 (Set.notMem_empty _)
        · by_cases hst : s = t
          · rw [hst] at hs
            obtain ⟨pq, p', T', -, -, hact, -⟩ := hs.join_inv hM.thr_t
            obtain ⟨Q', p₀, -, ha₁, -, -⟩ := hact.join_inv
            rw [hM.fj.th_a] at ha₁
            cases (Prod.mk.inj (Option.some.inj ha₁)).2
          · obtain ⟨σ', z, hFσ, ez, hstepσ, hM'⟩ := hM.step_other_down hF hs hst hsa haB
            exact Or.inl ⟨2, _, _, EStep.mk hFσ hstepσ (hdis ez), Relation.ReflTransGen.refl,
              FJStoppedRel.mid (hsub ez) haD' hM' hx (hsafe.weaken
                (Finset.subset_union_left.trans Finset.subset_union_left)
                (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))⟩
    | @ahead n u w a pp pp' px ps hj hj' hA hst₀ =>
      cases hA with
      | @mid D D' σ τ q hD haD hA' =>
        have hth := proof_sys_tr_th_stopped (Or.inl hstep) (hst₀ rfl)
        rcases (ahead_isim_join (M := M) hj hj').step _ _ _ u' (AheadRelD16.mid hD haD hA')
          hstep with ⟨m, w₁, w', h1, h2, h3⟩ | ⟨m, hm, h3⟩
        · exact Or.inl ⟨m, w₁, w', h1, h2,
            FJStoppedRel.ahead hj hj' h3 fun e => h3.proof_stopped_of e hth⟩
        · exact Or.inr ⟨m, hm, FJStoppedRel.ahead hj hj' h3 fun e => h3.proof_stopped_of e hth⟩
      | @done u w h1 h2 =>
        obtain ⟨w', hw', hR'⟩ :=
          (fewer_sim (M := M) (sem := sem) (E := E)).step u w u' ⟨h1, h2⟩ hstep
        exact Or.inl ⟨0, w', w', hw', Relation.ReflTransGen.refl,
          FJStoppedRel.ahead hj hj' (AheadRelD16.done hR'.1 hR'.2) fun e => absurd e (by decide)⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD hsafe =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True)
          (c' := Tree.bind c fun _ => r) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨3, acc, _, hmv, id, FJStoppedRel.start hsub (hsafe.weaken (sys_move_mono hmv)
        (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))⟩
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
      cases hmove with
      | @mk _ _ τ₁ _ q' B N l z' hF hmE hmv hfit' hd =>
        obtain ⟨z, hFσ, ez, -, -⟩ := hM.fits_down hF
        obtain ⟨σ₁, hmvσ, hM'⟩ := hM.move_down hF hmv
        obtain ⟨z₂', hF₂'⟩ := hfit'
        obtain ⟨z₂, hF₂, -⟩ := hM'.fits_down hF₂'
        refine ⟨2, acc, _, EMove.mk hFσ hmE hmvσ ⟨z₂, hF₂⟩ (by
          rw [ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)), id, FJStoppedRel.mid ?_
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD)) hM' hx (hsafe.weaken
            (Finset.subset_union_left.trans Finset.subset_union_left)
            (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))⟩
        rw [ez]
        exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    | @ahead n u w a pp pp' px ps hj hj' hA hst₀ =>
      cases hA with
      | @mid D D' σ τ q hD haD hA' =>
        have hth := proof_sys_tr_th_stopped (Or.inr ⟨acc, hmove⟩) (hst₀ rfl)
        obtain ⟨m, b', w', h1, h2, h3⟩ :=
          (ahead_isim_join (M := M) hj hj').move _ _ _ acc u' (AheadRelD16.mid hD haD hA') hmove
        exact ⟨m, b', w', h1, h2, FJStoppedRel.ahead hj hj' h3 fun e => h3.proof_stopped_of e hth⟩
      | @done u w h1 h2 =>
        obtain ⟨b', w', hw', hb, hR'⟩ :=
          (fewer_sim (M := M) (sem := sem) (E := E)).move u w acc u' ⟨h1, h2⟩ hmove
        exact ⟨0, b', w', hw', hb,
          FJStoppedRel.ahead hj hj' (AheadRelD16.done hR'.1 hR'.2) fun e => absurd e (by decide)⟩
  bot n u w hR hb := by
    cases hR with
    | start hD hsafe => exact (one_not_atBot hb).elim
    | @mid D D' σ τ q a pp pp' px ps x hD haD hM hx hsafe =>
      obtain ⟨s, p₁, hs⟩ := hb
      by_cases hsa : s = a
      · rw [hsa] at hs
        have e := (Prod.mk.inj (Option.some.inj (hM.thr_a.symm.trans hs))).1
        rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, t, ps, by rw [hM.thr_s, Tree.bot_bind]⟩
        · rw [Tree.ret_bind] at e
          exact (Tree.bot_ne_node _ _ e.symm).elim
        · rw [Tree.bind_node] at e
          exact (Tree.bot_ne_node _ _ e.symm).elim
      · by_cases hst : s = t
        · rw [hst] at hs
          exact (Tree.bot_ne_node _ _
            (Prod.mk.inj (Option.some.inj (hM.thr_t.symm.trans hs))).1.symm).elim
        · exact ⟨_, Relation.ReflTransGen.refl, s, p₁, (hM.fj.thr s hst hsa).symm.trans hs⟩
    | @ahead n u w a pp pp' px ps hj hj' hA _ =>
      exact (ahead_isim_join (M := M) hj hj').bot n u w hA hb

theorem FJStoppedRel.proof_same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJStoppedRel M sem E t P Q κs c r p n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) := by
  cases h with
  | start hD hsafe => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | mid hD haD hM hx hsafe =>
    exact ⟨rfl, fun he => absurd (FMap.mem_dom_of_eq_some hM.thr_t) (by rw [he]; simp)⟩
  | ahead hj hj' hA _ =>
    cases hA with
    | mid hD haD hA =>
      exact ⟨rfl, fun he => absurd (FMap.mem_dom_of_eq_some hA.1) (by rw [he]; simp)⟩
    | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

end Sim

end Pool

end SSA

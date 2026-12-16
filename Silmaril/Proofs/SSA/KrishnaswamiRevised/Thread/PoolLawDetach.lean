module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBeside.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawDetach.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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
  {M : Machine 𝔸 S W}

theorem TAct.proof_unframe_hdlRev {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    {T T₁ : Tbl 𝔸 W Fml} {p p₀ p₁ : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (hs₀ : M.SafeDRev sem Qr Sp D₀ c p₀) (hn : NodeOf c l B N c') (hact : TAct sem T p l T₁ p₁)
    (hj : Join p₀ (hdl W a Q) p) :
    ∃ p₁', TAct sem T p₀ l T₁ p₁' ∧ Join p₁' (hdl W a Q) p₁ := by
  have hp₀ : p₀.2.1.val a = none := not_mem_of_join_hdl hj
  cases hn with
  | @join b κ pq =>
    obtain ⟨Qf, y₀, hy₀, -⟩ := hs₀.unfold.join b κ rfl
    have hne : b ≠ a := by
      rintro rfl
      exact no_two_hdl hy₀ (join_comm hj)
    obtain ⟨Q', x, hjb, hb, hjb', rfl⟩ := hact.join_inv
    obtain ⟨x₀, h1, h2⟩ := join_hdl_left hjb hj
      (show (hdl W b Q').2.1.val a = none from FMap.val_single_of_ne hne.symm _)
    obtain ⟨p₁', h3, h4⟩ := join_xchg h1 hjb'
    exact ⟨p₁', .join b Q' pq h2 hb h3, h4⟩
  | @detach b κ =>
    obtain ⟨Qf, y₀, hy₀, -⟩ := hs₀.unfold.detach b κ rfl
    have hne : b ≠ a := by
      rintro rfl
      exact no_two_hdl hy₀ (join_comm hj)
    obtain ⟨Q', e, hjb, hQ', hb, he, rfl⟩ := hact.detach_inv
    obtain ⟨x₀, h1, h2⟩ := join_hdl_left hjb hj
      (show (hdl W b Q').2.1.val a = none from FMap.val_single_of_ne hne.symm _)
    exact ⟨x₀, .detach b Q' e h2 hQ' hb he, h1⟩
  | @newlock R κ ℓ pR =>
    obtain ⟨hP, pR₀, x₀', hpR₀, hx₀, -⟩ := hs₀.unfold.newlock R κ rfl
    obtain ⟨x, -, hl, hpR, hjn, hjn', rfl⟩ := hact.newlock_inv
    obtain rfl : pR = pR₀ := hP p pR pR₀ hpR hpR₀ (Sub.of_join_left hjn)
      (Sub.trans (Sub.of_join_left hx₀) (Sub.of_join_left hj))
    have hpRa : pR.2.1.val a = none := hdl_none_of_sub (Sub.of_join_left hx₀) hp₀
    obtain ⟨x₀, h1, h2⟩ := join_split_hdl hjn hj hpRa
    obtain ⟨p₁', h3, h4⟩ := join_xchg h1 hjn'
    exact ⟨p₁', .newlock ℓ R pR hP hl hpR h2 h3, h4⟩
  | @acquire ℓ κ r =>
    obtain ⟨cl, y, y₁, hh, hja, hl, hj₁, hj', rfl⟩ := hact.acquire_inv
    obtain ⟨y₀, h1, h2⟩ := join_hdl_left hja hj rfl
    obtain ⟨y₁₀, h3, h4⟩ := join_xchg h1 hj₁
    obtain ⟨p₁', h5, h6⟩ := join_xchg h4 hj'
    exact ⟨p₁', .acquire ℓ cl r hh h2 hl h3 h5, h6⟩
  | @release ℓ κ pR =>
    obtain ⟨cl₀, y₀', pR₀, y₁₀', -, hP, hjc₀, hpR₀, hjr₀, -⟩ := hs₀.unfold.release ℓ κ rfl
    obtain ⟨cl, y, y₁, hh, hjr, hl, hpR, hj₀, hj', rfl⟩ := hact.release_inv
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hjr)
    have hfml : cl₀.fml = cl.fml :=
      (cell_sub_fml (Sub.trans (Sub.of_join_right hjc₀) (Sub.of_join_left hj)) hcz).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hjr) hcz).1
    rw [hfml] at hP hpR₀
    obtain rfl : pR = pR₀ := hP p pR pR₀ hpR hpR₀
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hjr))
      (Sub.trans (Sub.of_join_left hjr₀)
        (Sub.trans (Sub.of_join_left hjc₀) (Sub.of_join_left hj)))
    have hpRa : pR.2.1.val a = none :=
      hdl_none_of_sub (Sub.trans (Sub.of_join_left hjr₀) (Sub.of_join_left hjc₀)) hp₀
    obtain ⟨y₀, h1, h2⟩ := join_hdl_left hjr hj rfl
    obtain ⟨y₁₀, h3, h4⟩ := join_split_hdl hj₀ h1 hpRa
    obtain ⟨p₁', h5, h6⟩ := join_xchg h3 hj'
    exact ⟨p₁', .release ℓ cl pR hh h2 hl hpR h4 h5, h6⟩
  | @destroy ℓ κ r =>
    obtain ⟨R, y, hjd, hl, hjd', rfl⟩ := hact.destroy_inv
    obtain ⟨y₀, h1, h2⟩ := join_hdl_left hjd hj rfl
    obtain ⟨p₁', h3, h4⟩ := join_xchg h1 hjd'
    exact ⟨p₁', .destroy ℓ R r h2 hl h3, h4⟩

variable {E : Env 𝔸 W Fml X} {t a : 𝔸} {k : ThrKind.{u}}
  {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_db_isimRev {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml} (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hj : Join p₀ (hdl W a Q) p) (hQ : ∀ x ∈ sem Q, x = emp)
    (hs₀ : M.SafeDRev sem Qr Sp D₀ (Tree.node ⟨.inr k, v⟩ κ) p₀) :
    (sys M sem E).ISim (sys M sem E) (DBRel (S := S) sem E t a κ p Q) where
  step n u w u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q hD =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨l, x, T₁, p₁, hn, hact, rfl⟩ := hs.node_inv (FMap.val_single_self _ _) hk hk'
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
        obtain ⟨p₁', h1, h2⟩ := TAct.proof_unframe_hdlRev hs₀ (hn κ) hact hj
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

theorem LeSRev.proof_detach_past {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    LeSRev M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p := by
  obtain ⟨Q, p₀, hj, -, -⟩ := hs.unfold.detach a _ rfl
  exact ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o _ hSt _ _ =>
    PoolLe.of_isim (da_isim hSt.env.fresh (da_mid hk hk')) (fun _ _ _ h => h.same)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ)
        (κ' := fun x => detachN a (κ x)) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj)))⟩

theorem LeSRev.proof_past_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    LeSRev M sem Sp D (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x))
      (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p := by
  obtain ⟨Q, p₀, hj, hQ, hs₀⟩ := hs.unfold.detach a _ rfl
  exact ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o _ hSt _ _ =>
    PoolLe.of_isim (proof_db_isimRev hk hk' hj hQ hs₀) (fun _ _ _ h => h.same)
      (DBRel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))⟩

end Pool

end SSA

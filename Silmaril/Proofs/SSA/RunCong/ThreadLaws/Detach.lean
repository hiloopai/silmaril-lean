module

public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Common
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawDetachR.Thms

/-!
Adaptations of Krishnaswami’s PoolLawDetach, PoolLawDetachFork and PoolLawDetachR.
Removing a handle needs only the current instruction at the smaller part.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 9,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril proofs, 17 December 2026.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

variable {t a : 𝔸}

/-- Detach immediately, in the same environment. Soundness of the successor
provides the permissions of the next node on the part without the handle. -/
private theorem head_after_detach {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hv : Sound M sem E (D, σ, q)) (ht : σ.pool.val t = some (detachN a c, p)) :
    ∃ Q p₀ D', Join p₀ (hdl W a Q) p ∧ (∀ x ∈ sem Q, x = emp) ∧ RunHead M sem D' c p₀ := by
  obtain ⟨Q, p₀, hj, hQ⟩ := not_thrFault_detach (hv.thread ht).1
  obtain ⟨z, hf⟩ := hv.here.fits
  obtain ⟨_, _, _, hact⟩ := hf.detach ht hj hQ
  have e := EStep.mk (D := D) hf (Step.detach (M := M) (g := E.part q) ht hact)
    (Finset.disjoint_empty_left _)
  exact ⟨Q, p₀, _, hj, hQ, (hv.step e).runHead (FMap.val_insert_self _ _ _)⟩

theorem RunLaw.unframe_hdl {D₀ : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    {T T₁ : Tbl 𝔸 W Fml} {p p₀ p₁ : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (hs₀ : RunHead M sem D₀ c p₀) (hn : NodeOf c l B N c') (hact : TAct sem T p l T₁ p₁)
    (hj : Join p₀ (hdl W a Q) p) :
    ∃ p₁', TAct sem T p₀ l T₁ p₁' ∧ Join p₁' (hdl W a Q) p₁ := by
  have hp₀ : p₀.2.1.val a = none := not_mem_of_join_hdl hj
  cases hn with
  | @join b κ pq =>
    obtain ⟨Qf, y₀, hy₀, -⟩ := hs₀.join b κ rfl
    have hne : b ≠ a := by
      rintro rfl
      exact no_two_hdl hy₀ (join_comm hj)
    obtain ⟨Q', x, hjb, hb, hjb', rfl⟩ := hact.join_inv
    obtain ⟨x₀, h1, h2⟩ := join_hdl_left hjb hj
      (show (hdl W b Q').2.1.val a = none from FMap.val_single_of_ne hne.symm _)
    obtain ⟨p₁', h3, h4⟩ := join_xchg h1 hjb'
    exact ⟨p₁', .join b Q' pq h2 hb h3, h4⟩
  | @detach b κ =>
    obtain ⟨Qf, y₀, hy₀, -⟩ := hs₀.detach b κ rfl
    have hne : b ≠ a := by
      rintro rfl
      exact no_two_hdl hy₀ (join_comm hj)
    obtain ⟨Q', e, hjb, hQ', hb, he, rfl⟩ := hact.detach_inv
    obtain ⟨x₀, h1, h2⟩ := join_hdl_left hjb hj
      (show (hdl W b Q').2.1.val a = none from FMap.val_single_of_ne hne.symm _)
    exact ⟨x₀, .detach b Q' e h2 hQ' hb he, h1⟩
  | @newlock R κ ℓ pR =>
    obtain ⟨hP, pR₀, x₀', hpR₀, hx₀, -⟩ := hs₀.newlock R κ rfl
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
    obtain ⟨cl₀, y₀', pR₀, y₁₀', -, hP, hjc₀, hpR₀, hjr₀, -⟩ := hs₀.release ℓ κ rfl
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

section Node

variable {k : ThrKind.{u}} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

private theorem db_isim_head {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml} (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hj : Join p₀ (hdl W a Q) p) (hQ : ∀ x ∈ sem Q, x = emp)
    (hs₀ : RunHead M sem D₀ (Tree.node ⟨.inr k, v⟩ κ) p₀) :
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
        obtain ⟨p₁', h1, h2⟩ := RunLaw.unframe_hdl hs₀ (hn κ) hact hj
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

theorem RunLaw.detach_past (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hs : ValidRuns M sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p := by
  refine ⟨RunLaw.of_valid_pools hW hs hs' fun E _ D₁ q t T o _ hSt hK hK' hv hv' => ?_,
    RunLaw.of_valid_pools hW hs' hs fun E _ D₁ q t T o _ hSt hK hK' hv hv' => ?_⟩
  · obtain ⟨Q, p₀, hj, _⟩ := not_thrFault_detach (hv.sound.thread (FMap.val_single_self _ _)).1
    exact PoolLeR.of_isim hW (da_isim hSt.env.fresh (da_mid hk hk')) (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ)
        (κ' := fun x => detachN a (κ x)) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj))) hK hK' hv.sound hv'.sound
  · obtain ⟨Q, p₀, D', hj, hQ, hs₀⟩ := head_after_detach hv'.sound (FMap.val_single_self _ _)
    exact PoolLeR.of_isim hW (db_isim_head hk hk' hj hQ hs₀) (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu hGv hKu hKv hne hd => h.dead hW hE hsem hGu hGv hKu hKv hne hd)
      (DBRel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))
      hK hK' hv.sound hv'.sound

end Node

section Fork

variable {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

private theorem dfb_isim_head {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml} (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp)
    (hs₀ : RunHead M sem D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p₀) :
    (sys M sem E).ISim (sys M sem E) (DFRelD16 (S := S) sem E t a κ p Q) where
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
        obtain ⟨-, pc₀, pp₀, hpc₀, hjc₀, -⟩ := hs₀.fork P Qf κ rfl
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
          DFRelD16.ahead (c := κ (Sum.inl b)) hpa' (AheadRelD16.mid ?_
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
          exact (fork_then_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    | @ahead n u w c p₁ p₁' hj₁ hA =>
      rcases (ahead_isim_detach (M := M) hj₁).step n u w u' hA hstep with
        ⟨m, w₁, w', h1, h2, h3⟩ | ⟨m, hm, h3⟩
      · exact Or.inl ⟨m, w₁, w', h1, h2, DFRelD16.ahead hj₁ h3⟩
      · exact Or.inr ⟨m, hm, DFRelD16.ahead hj₁ h3⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD haD =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True)
          (c' := detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨2, acc, _, hmv, id, DFRelD16.start hsub (hDD haD)⟩
    | @ahead n u w c p₁ p₁' hj₁ hA =>
      obtain ⟨m, b', w', h1, h2, h3⟩ := (ahead_isim_detach (M := M) hj₁).move n u w acc u' hA hmove
      exact ⟨m, b', w', h1, h2, DFRelD16.ahead hj₁ h3⟩
  bot n u w hR hb := by
    cases hR with
    | start hD haD => exact (one_not_atBot hb).elim
    | @ahead n u w c p₁ p₁' hj₁ hA => exact (ahead_isim_detach (M := M) hj₁).bot n u w hA hb

theorem RunLaw.detach_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸}
    (hs : ValidRuns M sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p := by
  refine ⟨RunLaw.of_valid_pools hW hs hs' fun E _ D₁ q t T o _ hSt hK hK' hv hv' => ?_,
    RunLaw.of_valid_pools hW hs' hs fun E _ D₁ q t T o _ hSt hK hK' hv hv' => ?_⟩
  · obtain ⟨Q, p₀, hj, _⟩ := not_thrFault_detach (hv.sound.thread (FMap.val_single_self _ _)).1
    exact PoolLeR.of_isim hW (da_isim hSt.env.fresh daf_mid) (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (κ' := detachK a κ)
        (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q)
        (Finset.Subset.refl D₁) (hSt.part (mem_supp_of_hdl hj))) hK hK' hv.sound hv'.sound
  · obtain ⟨Q, p₀, D', hj, hQ, hs₀⟩ := head_after_detach hv'.sound (FMap.val_single_self _ _)
    exact PoolLeR.of_isim hW (dfb_isim_head hj hQ hs₀) (fun _ _ _ h => h.same)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (DFRelD16.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj))) hK hK' hv.sound hv'.sound

end Fork

end SSA.Pool

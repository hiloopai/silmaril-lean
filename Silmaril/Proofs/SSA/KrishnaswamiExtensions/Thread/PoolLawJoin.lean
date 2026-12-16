module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawJoin.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawJoin.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} {t a b : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_jj_isim (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B)
    (hb : ∃ (Qb : Fml) (x : Part 𝔸 W Fml), Join x (hdl W b Qb) p) :
    (sys M sem E).ISim (sys M sem E) (JJRel (S := S) sem E t a b r p) where
  step n u v u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q hD haD =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨pq, p₁, T', rfl, rfl, hact, rfl⟩ := hs.join_inv (FMap.val_single_self _ _)
        obtain ⟨Q, p₀, hj, hth, hj', rfl⟩ := hact.join_inv
        refine Or.inr ⟨1, by decide, ?_⟩
        rw [one_setThr]
        exact JJRel.mid (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (Finset.mem_union_left _ (Finset.mem_union_left _ haD))
          (Finset.subset_union_right.trans Finset.subset_union_left)
          (hF.good.stopped a Q pq hth) hth hj hj'
          ⟨z, (prel_one T s _ _ p tk out rest).fitsAt hF⟩
    | @mid D D' T tk out rest q Q pq p₀ p₁ hD haD hpD hpq hth hj hj' hFv =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨pb, p₂, T', rfl, rfl, hact, rfl⟩ := hs.join_inv (FMap.val_single_self _ _)
        obtain ⟨Qb, x₁, hjb, hthb, hjb', rfl⟩ := hact.join_inv
        have hne : b ≠ a := by
          rintro rfl
          rw [show (T.thDel b).th.val b = none from FMap.val_erase_self _ _] at hthb
          cases hthb
        have hthb' : T.th.val b = some (Qb, .stopped pb) :=
          (FMap.val_erase_of_ne _ hne).symm.trans hthb
        -- the whole of the left after its step
        obtain ⟨zL, hzL, eL⟩ := TAct.fitsAt_thr_fst hact trivial hF (FMap.val_single_self _ _) r
        rw [one_setThr] at hzL
        -- the whole of the right
        obtain ⟨z₀, hz₀⟩ := hFv
        obtain ⟨z', hz', e₀⟩ := (Behind.stopped hpq hth).fits_up (c' := joinN b r) hj hj' hz₀
        obtain rfl : z' = z := hz'.prod.func hF.prod
        -- the right joins `b`
        obtain ⟨Qb', x, hx⟩ := hb
        obtain ⟨rfl, y, hy, hact1⟩ := hz₀.join (FMap.val_single_self _ _) hx hthb'
        have hstep1 := Step.join (M := M) (g := E.part q) (FMap.val_single_self _ _) hact1
        have e1 := EStep.mk (D := D') hz₀ hstep1 (Finset.disjoint_empty_left _)
        obtain ⟨z₁, hz₁, e₁⟩ := TAct.fitsAt_thr_fst hact1 trivial hz₀ (FMap.val_single_self _ _)
          (joinN a r)
        rw [one_setThr] at hz₁ e1
        -- the right joins `a`
        have hya : y.2.1.val a = some ⟨Q⟩ := by
          have h1 : p.2.1.val a = some ⟨Q⟩ := hdl_sub ⟨p₀, hj⟩
          have h2 : x.2.1.val a = some ⟨Q⟩ := by
            rw [← FMap.join_val_right_none hx.2.1
              (show (hdl W b Qb).2.1.val a = none from FMap.val_single_of_ne (Ne.symm hne) _)]
            exact h1
          exact hdl_sub (Sub.trans (Sub.of_join_right (join_hdl_erase h2)) (Sub.of_join_left hy))
        have htha : (T.thDel b).th.val a = some (Q, .stopped pq) :=
          (FMap.val_erase_of_ne _ (Ne.symm hne)).trans hth
        obtain ⟨-, y', -, hact2⟩ := hz₁.join (FMap.val_single_self _ _) (join_hdl_erase hya) htha
        have hstep2 := Step.join (M := M) (g := E.part q)
          (σ := (⟨T.thDel b, FMap.single s (joinN a r, y), tk, out, rest⟩ : Cfg 𝔸 S W Fml X))
          (FMap.val_single_self _ _) hact2
        have e2 := EStep.mk (D := D' ∪ supp pb ∪ supp z₀.1) hz₁ hstep2
          (Finset.disjoint_empty_left _)
        obtain ⟨z₂, hz₂, e₂⟩ := TAct.fitsAt_thr_fst hact2 trivial hz₁ (FMap.val_single_self _ _) r
        rw [one_setThr] at hz₂ e2
        -- the two tables are the same; so are the wholes, and the parts of the thread
        rw [Tbl.thDel_comm b a] at hz₂ e2
        obtain rfl : z₂ = zL := hzL.whole_eq hz₂ rfl
          (e₂.1.trans (e₁.1.trans (e₀.1.symm.trans eL.1.symm)))
          (e₂.2.trans (e₁.2.trans (e₀.2.symm.trans eL.2.symm)))
        obtain rfl : y' = p₂ := hzL.one_part_eq hz₂
        refine Or.inl ⟨0, _, _, e1, Relation.ReflTransGen.single e2, ?_⟩
        rw [one_setThr]
        refine JJRel.done ?_ rfl
        show D' ∪ supp pb ∪ supp z₀.1 ∪ supp pq ∪ supp z₁.1 ⊆ D ∪ supp pb ∪ supp z'.1
        rw [e₁.1, ← e₀.1]
        intro c hc
        simp only [Finset.mem_union] at hc ⊢
        rcases hc with (((h | h) | h) | h) | h
        · exact Or.inl (Or.inl (hD h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl (hpD h))
        · exact Or.inr h
    | @done u v h1 h2 =>
      obtain ⟨v', hv', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u v u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, v', v', hv', Relation.ReflTransGen.refl, JJRel.done hR'.1 hR'.2⟩
  move n u v acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD haD =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True) (c' := joinN b (joinN a r)) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨2, acc, _, hmv, id, JJRel.start hsub (hDD haD)⟩
    | @mid D D' T tk out rest q Q pq p₀ p₁ hD haD hpD hpq hth hj hj' hFv =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hst, hFv₁, hmv⟩ :=
        EMove.ahead_down hfr hj hj' hD haD (Behind.stopped hpq hth) hFv hmove
      exact ⟨1, acc, _, hmv, id,
        JJRel.mid hsub (hDD haD) (hpD.trans hDD) hpq (hst pq hth) hj hj' hFv₁⟩
    | @done u v h1 h2 =>
      obtain ⟨b', v', hv', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u v acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', v', hv', hb, JJRel.done hR'.1 hR'.2⟩
  bot n u v hR hb := by
    cases hR with
    | start hD haD => exact (one_not_atBot hb).elim
    | mid hD haD hpD hpq hth hj hj' hFv => exact (one_not_atBot hb).elim
    | @done u v h1 h2 =>
      refine ⟨v, Relation.ReflTransGen.refl, ?_⟩
      show v.2.1.AtBot
      rw [h2]
      exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem JJRel.proof_same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : JJRel sem E t a b r p n u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | start hD haD => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | mid hD haD hpD hpq hth hj hj' hFv =>
    exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

theorem LeS.proof_join_join {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    LeS M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p := by
  obtain ⟨Qa, pa, hja, -⟩ := hs.unfold.join a _ rfl
  obtain ⟨Qb, pb, hjb, -⟩ := hs'.unfold.join b _ rfl
  exact ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o _ hSt _ _ =>
    PoolLe.of_isim (proof_jj_isim hSt.env.fresh ⟨Qb, pb, hjb⟩) (fun _ _ _ h => h.proof_same)
      (JJRel.start (sem := sem) (E := E) (t := t) (a := a) (b := b) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hja)))⟩

end Pool

end SSA

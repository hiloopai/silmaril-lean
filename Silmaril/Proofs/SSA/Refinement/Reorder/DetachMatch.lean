module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.HandleFrame

/-! Adapted from Neel Krishnaswami’s `PoolLawDetach` at `dc292323`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs.Handles

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {t a : 𝔸} {k : ThrKind.{u}}
  {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem late_sim {o : Option Fml}
    {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml} (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hj : Join p₀ (hdl W a Q) p) (hQ : ∀ x ∈ sem Q, x = emp)
    (hs₀ : LocalOutcomes.Permitted M sem D₀ o p₀ ⟨.inr k, v⟩) :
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
        obtain ⟨p₁', h1, h2⟩ := unframe
          (fun _ _ eq => Tree.node_act_inj eq ▸ hs₀) hF.good (hn κ) hact hj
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

end SSA.Refinement.Reorder.Proofs.Handles

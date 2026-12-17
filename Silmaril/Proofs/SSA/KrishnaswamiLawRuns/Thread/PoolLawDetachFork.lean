module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawDetachFork.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawDetachFork.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8. See docs/ssa/ssa-v2/comparisons/krishnaswami-law-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X} {t a : 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem dfb_isim {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml} (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp)
    {Rel : SafeRelD 𝔸 S W Fml X}
    (hs₀ : M.SafeDFRev sem Rel Qr Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p₀) :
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
        obtain ⟨-, pc₀, pp₀, hpc₀, hjc₀, -⟩ := hs₀.fork P Qf κ rfl
        obtain rfl : pc = pc₀ := hP p pc pc₀ hpc hpc₀ (Sub.of_join_left hjc)
          (Sub.trans (Sub.of_join_left hjc₀) (Sub.of_join_left hj))
        obtain ⟨x, hx, hpx⟩ := join_assoc hjc₀ hj
        obtain rfl : x = pp := join_cancel (join_comm hpx) (join_comm hjc)
        obtain ⟨pp₀', hjb₀, hpa'⟩ := join_xchg hx hjb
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

theorem LeS.fork_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    LeSRev M sem Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ))
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p := by
  obtain ⟨Q, p₀, hj, hQ, hs₀⟩ := hs.unfold.detach a _ rfl
  exact ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o _ hSt _ _ =>
    PoolLe.of_isim (dfb_isim hj hQ hs₀.unfold) (fun _ _ _ h => h.same)
      (DFRelD16.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj)))⟩

end LawRuns.SC.Pool.Proofs

end SSA

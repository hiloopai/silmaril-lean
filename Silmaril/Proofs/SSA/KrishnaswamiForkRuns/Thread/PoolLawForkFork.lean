module

public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkFork.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkFork.lean
   Revision da05da6f8d7475cbe0d10f7d96104f91d302e04c. See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-runs.md. -/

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
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

section FF

variable [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {t : 𝔸} {P₁ Q₁ P₂ Q₂ : Fml}
  {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X} {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

theorem ff_isim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named D₀) :
    (sys M sem E).ISim (sys M sem E) (FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r) where
  step n u w u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q p hD hD₀ hK hsV =>
      have hK' := Known.step hW (s := (D, _, q)) hK hstep
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        have ht₀ : (⟨T, FMap.single s
            (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b, p), tk, out, rest⟩ :
            Cfg 𝔸 S W Fml X).pool.val s = some (_, p) := FMap.val_single_self _ _
        obtain ⟨pc₁, pp₁, pp₁', z₀, a, T', rfl, rfl, hP₁, hpc₁, hj₁, hap, hao, hact, hz₀, haz,
          rfl⟩ := hs.fork_inv ht₀
        obtain ⟨haT, hja, rfl⟩ := hact.fork_inv
        obtain rfl : z = z₀ := hF.prod.func hz₀
        obtain ⟨htD, -, -⟩ := Cfg.supports_thr hK.pool ht₀
        have hzD := hK.supports_whole hsem hF
        obtain ⟨b', hb'⟩ := Infinite.exists_notMem_finset (D ∪ {a})
        simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb'
        obtain ⟨hb'D, hb'a⟩ := hb'
        obtain ⟨hb'h, hb'r, hb'z⟩ := Part.none_of_supports hzD hb'D
        obtain ⟨hTb', htkb', houtb'⟩ := Cfg.none_of_supports hK.pool hb'D
        have hb't : b' ≠ s := fun e => hb'D (e ▸ htD)
        have hab : a ≠ b' := fun e => hb'a e.symm
        have hat : a ≠ s := fun e => hap (by
          rw [e]
          exact FMap.mem_dom_of_eq_some ht₀)
        have haD : a ∉ D ∪ supp z.1 := Finset.disjoint_singleton_left.1 hd
        have htτ₀ : (⟨T, FMap.single s
            (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩ :
            Cfg 𝔸 S W Fml X).pool.val s = some (_, p) := FMap.val_single_self _ _
        obtain ⟨hP₂, pc₂, pp₂, hpc₂, hj₂⟩ := not_thrFault_fork (hsV.thread htτ₀).1
        obtain ⟨e₀, -, hpe⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
        rw [Cfg.part_thr_of ht₀] at hpe
        have hpb' : p.2.1.val b' = none :=
          hdl_none_of_sub (Sub.of_join_left hpe) (FMap.not_mem_dom_iff.1 hb'h)
        obtain ⟨pp₂', hj₄⟩ : ∃ x, Join pp₂ (hdl W b' Q₂) x := ⟨_, join_hdl_of_not_mem Q₂
          (FMap.not_mem_dom_iff.2 (hdl_none_of_sub ⟨pc₂, hj₂⟩ hpb'))⟩
        have hFτ₀ : FitsAt sem (⟨T, FMap.single s
            (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩ :
            Cfg 𝔸 S W Fml X) (E.part q) z := (prel_one T s _ _ p tk out rest).fitsAt hF
        have hb'p : b' ∉ (FMap.single s
            (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p)).dom :=
          FMap.not_mem_dom_iff.2 (by simp [hb't])
        have step1 := Step.fork (M := M) (sem := sem) (g := E.part q) htτ₀ hP₂ hpc₂ hj₂ hb'p
          (FMap.not_mem_dom_iff.2 houtb') (TAct.fork b' Q₂ hTb' hj₄) hFτ₀.prod hb'r
        have e1 := EStep.mk (D := D') hFτ₀ step1 (Finset.disjoint_singleton_left.2 fun h =>
          (Finset.mem_union.1 h).elim (fun h => hb'D (hD h)) hb'z)
        obtain ⟨-, pc₁', ppV, hpc₁', hj₅⟩ := not_thrFault_fork ((hsV.step e1).thread
          (t := s) (c := forkN P₁ Q₁ k₁ fun a => r a b') (p := pp₂')
          (FMap.val_insert_self _ _ _)).1
        have hy := join_hdl_of_not_mem Q₂ (FMap.not_mem_dom_iff.2 hpb')
        obtain ⟨bc, hbc, hbc'⟩ := join_assoc hj₂ hy
        obtain rfl : pp₂' = bc := join_func hj₄ hbc
        obtain rfl : pc₁ = pc₁' := hP₁ _ pc₁ pc₁' hpc₁ hpc₁'
          (Sub.trans (Sub.of_join_left hj₁) (Sub.of_join_left hy))
          (Sub.trans (Sub.of_join_left hj₅) (Sub.of_join_right hbc'))
        obtain ⟨pp, ppV', hj₆, hsplit, hhd⟩ := ff_split hj₁ hja hj₂ hj₄ hj₅ hpb' hab
        obtain ⟨z₁, hF₁, ez₁, er₁⟩ := hFτ₀.fork htτ₀ hj₂ hb'p (FMap.not_mem_dom_iff.2 houtb')
          hTb' hj₄ hb'r k₂ (forkN P₁ Q₁ k₁ fun a => r a b')
        have step2 := Step.fork (M := M) (sem := sem) (g := E.part q)
          (σ := ((((⟨T, FMap.single s
            (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩ :
            Cfg 𝔸 S W Fml X).setThr b' k₂ pc₂).withTbl (T.thIns b' (Q₂, .running))).setThr s
              (forkN P₁ Q₁ k₁ fun a => r a b') pp₂').setTok b' Q₂)
          (FMap.val_insert_self _ _ _) hP₁ hpc₁ hj₅
          (FMap.not_mem_dom_iff.2 (by
            show (((FMap.single s _).insert b' _).insert s _).val a = none
            rw [FMap.val_insert_of_ne _ hat, FMap.val_insert_of_ne _ hab]
            simp [hat]))
          hao (TAct.fork a Q₁ ((FMap.val_insert_of_ne _ hab _).trans haT) hj₆) hF₁.prod (by
            rw [er₁, FMap.dom_insert]
            exact fun h => (Finset.mem_insert.1 h).elim hab haz)
        have e2 := EStep.mk (D := D' ∪ {b'} ∪ supp z.1) hF₁ step2
          (Finset.disjoint_singleton_left.2 fun h => by
            rw [ez₁] at h
            simp only [Finset.mem_union, Finset.mem_singleton] at h haD
            rcases h with ((h | h) | h) | h
            · exact haD (Or.inl (hD h))
            · exact hab h
            · exact haD (Or.inr h)
            · exact haD (Or.inr h))
        refine Or.inl ⟨1, _, _, e1, Relation.ReflTransGen.single e2, FFRel.mid
          (D := D ∪ {a} ∪ supp z.1 ∪ {b'})
          ⟨hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', 1,
            fun _ _ => rfl, ?_, ?_⟩ ?_
          (FJThr.start2 (cL := forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) hb't hab hTb'
            htkb' houtb' hsplit hhd) hpc₂ (step2.fits ⟨z₁, hF₁⟩)⟩
        · rw [FinPerm.map_eq_of_fixes fun _ _ => rfl]
          refine Finset.disjoint_singleton_right.2 fun h => ?_
          simp only [Finset.mem_union, Finset.mem_singleton] at h
          rcases h with (h | h) | h
          · exact hb'D h
          · exact hb'a h
          · exact hb'z h
        · rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul]
          rfl
        · rw [ez₁]
          intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
          have := @hD x
          tauto
    | @mid u D D' σ τ q a b' pp pp' pc ps hFr hD hM hpc hfit =>
      obtain ⟨u₁', hstep₁, hFr'⟩ :=
        (fresh_sim (M := M) hW hE hsem hN {b'}).step _ _ _ hFr hstep
      obtain ⟨F, hD₀F, hFb', eDF, hKF⟩ := hFr.known hN
      have eDF' : D = F ∪ {b'} := eDF
      have hb'F : b' ∉ F := Finset.disjoint_singleton_right.1 hFb'
      have hb'D : b' ∈ D := by
        rw [eDF']
        exact Finset.mem_union_right _ (Finset.mem_singleton_self b')
      cases hstep₁ with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have hb'B : b' ∉ B := fun h' =>
          Finset.disjoint_left.1 hd h' (Finset.mem_union_left _ hb'D)
        have hdis : Disjoint B (D' ∪ supp z'.1) := by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)
        have hsub : D' ∪ N ∪ supp z'.1 ⊆ D ∪ N ∪ supp z.1 := by
          rw [← ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
        by_cases hst : s = t
        · rw [hst] at hs
          obtain ⟨pcU, ppU, ppU', z₁, b, T', rfl, rfl, hP₂, hpcU, hjU, hbp, hbo, hact, hz₁,
            hbz, rfl⟩ := hs.fork_inv hM.thr_s
          obtain ⟨hbT, hjb, rfl⟩ := hact.fork_inv
          obtain rfl : pc = pcU := hP₂ ps pc pcU hpc hpcU (Sub.of_join_left hM.split)
            (Sub.of_join_left hjU)
          obtain rfl : pp = ppU := join_cancel (join_comm hM.split) (join_comm hjU)
          have hbD : b ∉ D := fun h =>
            Finset.disjoint_singleton_left.1 hd (Finset.mem_union_left _ h)
          have hbF : b ∉ F := fun h => hbD (by
            rw [eDF']
            exact Finset.mem_union_left _ h)
          have hbb' : b ≠ b' := fun e => hbD (by
            rw [e]
            exact hb'D)
          have hfix : ∀ x ∈ (↑F : Set 𝔸), FinPerm.swap b b' x = x := fun x hx =>
            FinPerm.swap_apply_of_ne_of_ne (fun e => hbF (e ▸ Finset.mem_coe.1 hx))
              (fun e => hb'F (e ▸ Finset.mem_coe.1 hx))
          have eτ := hM.fork_swap hW hKF.pool hbF hb'F hjb
          obtain ⟨hD₀', hKu', π', hπ', hds', e'⟩ := hFr'
          have eD₁ : D ∪ {b} ∪ supp z.1 = u'.1.map π'.toEmbedding ∪ {b'} :=
            congrArg Prod.fst e'
          have eσ₁ := congrArg (fun x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q => x.2.1) e'
          have eq₁ : q = π' • u'.2.2 :=
            congrArg (fun x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q => x.2.2) e'
          have hmemF : ∀ x, x ∈ D ∪ {b} ∪ supp z.1 → x ≠ b' → x ∈ u'.1.map π'.toEmbedding :=
            fun x hx hxb => by
              rw [eD₁] at hx
              exact (Finset.mem_union.1 hx).resolve_right fun h => hxb (Finset.mem_singleton.1 h)
          refine Or.inr ⟨0, by decide, FFRel.done ⟨hD₀', hKu', FinPerm.swap b b' * π',
            fun x hx => ?_, fun x hx => ?_, Prod.ext ?_ ?_⟩⟩
          · rw [FinPerm.mul_apply, hπ' x hx]
            exact hfix x (Finset.mem_coe.2 (hD₀F hx))
          · rw [map_mul_perm, FinPerm.mem_map, FinPerm.swap_inv]
            by_cases hxb : x = b'
            · rw [hxb, FinPerm.swap_apply_right]
              exact hmemF b (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_singleton_self b))) hbb'
            · have hxD : x ∈ D := hD hx
              rw [FinPerm.swap_apply_of_ne_of_ne (fun e : x = b => hbD (e ▸ hxD)) hxb]
              exact hmemF x (Finset.mem_union_left _ (Finset.mem_union_left _ hxD)) hxb
          · show τ = (FinPerm.swap b b' * π') • u'.2.1
            rw [mul_smul]
            exact eτ.trans (congrArg (fun c => FinPerm.swap b b' • c) eσ₁)
          · show q = (FinPerm.swap b b' * π') • u'.2.2
            rw [mul_smul, ← eq₁]
            exact (hKF.state _ hfix).symm
        · obtain ⟨τ', hstepτ, hM'⟩ := hM.step_other_up hFτ hs hst hb'B
          exact Or.inl ⟨1, _, _, EStep.mk hFτ hstepτ hdis, Relation.ReflTransGen.refl,
            FFRel.mid hFr' hsub hM' hpc (hstepτ.fits ⟨z', hFτ⟩)⟩
    | @done _ _ hRen =>
      obtain ⟨v', hv', hR'⟩ := (ren_sim (M := M) hW hE hsem hN).step u w u' hRen hstep
      exact Or.inl ⟨0, v', v', hv', Relation.ReflTransGen.refl, FFRel.done hR'⟩
  move n u w acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q p hD hD₀ hK hsV =>
      have hK' := Known.move (s := (D, _, q)) hK hmove
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True)
          (c' := forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨2, acc, _, hmv, id, FFRel.start hsub (hD₀.trans hDD) hK' (hsV.move hmv)⟩
    | @mid u D D' σ τ q a b' pp pp' pc ps hFr hD hM hpc hfit =>
      obtain ⟨acc₁, u₁', hmove₁, hacc, hFr'⟩ :=
        (fresh_sim (M := M) hW hE hsem hN {b'}).move _ _ _ _ hFr hmove
      obtain ⟨F, hD₀F, hFb', eDF, hKF⟩ := hFr.known hN
      have eDF' : D = F ∪ {b'} := eDF
      have hb'D : b' ∈ D := by
        rw [eDF']
        exact Finset.mem_union_right _ (Finset.mem_singleton_self b')
      cases hmove₁ with
      | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨z', hFτ⟩ := hfit
        obtain ⟨z₀, hF₀, ez, er, haz⟩ := hM.fits_down hFτ
        obtain rfl : z = z₀ := hF.prod.func hF₀.prod
        have hmade : b' ∉ l.made := fun h' => Finset.disjoint_left.1 hd
          (hN.fresh _ _ _ _ _ _ hmE h') (Finset.mem_union_left _ hb'D)
        obtain ⟨τ₁, hmvτ, hM'⟩ := hM.move_up hFτ hmv hmade
        obtain ⟨z₂, hF₂⟩ := hfit'
        obtain ⟨z₂', hF₂', -⟩ := hM'.fits_up hF₂ (hmv.no_run hF hF₂.prod haz hmade)
        exact ⟨1, acc₁, _, EMove.mk hFτ hmE hmvτ ⟨z₂', hF₂'⟩ (by
          rw [← ez]
          exact hd.mono_right (Finset.union_subset_union_left hD)), hacc, FFRel.mid hFr' (by
          rw [← ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)) hM' hpc
          ⟨z₂', hF₂'⟩⟩
    | @done _ _ hRen =>
      obtain ⟨b₁, v', hv', hb, hR'⟩ :=
        (ren_sim (M := M) hW hE hsem hN).move u w acc u' hRen hmove
      exact ⟨0, b₁, v', hv', hb, FFRel.done hR'⟩
  bot n u w hR hb := by
    cases hR with
    | start hD hD₀ hK hsV => exact (one_not_atBot hb).elim
    | @mid u D D' σ τ q a b' pp pp' pc ps hFr hD hM hpc hfit =>
      obtain ⟨s, p₁, hs⟩ := (fresh_sim (M := M) hW hE hsem hN {b'}).bot _ _ hFr hb
      by_cases hst : s = t
      · rw [hst] at hs
        exact (Tree.bot_ne_node _ _
          (Prod.mk.inj (Option.some.inj (hM.thr_s.symm.trans hs))).1.symm).elim
      · have hsb : s ≠ b' := fun e => by
          rw [e, hM.fj.no_a] at hs
          cases hs
        exact ⟨_, Relation.ReflTransGen.refl, s, p₁, (hM.fj.thr s hst hsb).trans hs⟩
    | @done _ _ hRen =>
      exact ⟨w, Relation.ReflTransGen.refl, (ren_sim (M := M) hW hE hsem hN).bot u w hRen hb⟩

theorem FFRel.same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r n u v) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) ∧ v.2.2 = π • u.2.2 ∧
      (u.2.1.pool.dom = ∅ → v.2.1 = π • u.2.1) := by
  cases h with
  | start hD hD₀ hK hsV =>
    exact ⟨1, fun _ _ => rfl, (one_smul _ _).symm, fun he =>
      absurd (Finset.mem_singleton_self t) (by
        rw [show ({t} : Finset 𝔸) = ∅ from he]
        simp)⟩
  | @mid u D D' σ τ q a b' pp pp' pc ps hFr hD hM hpc hfit =>
    obtain ⟨-, -, π, hπ, -, e⟩ := hFr
    have eσ : σ = π • u.2.1 :=
      congrArg (fun x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q => x.2.1) e
    refine ⟨π, hπ, congrArg (fun x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q => x.2.2) e,
      fun he => absurd (FMap.mem_dom_of_eq_some hM.thr_s) ?_⟩
    rw [eσ, Cfg.smul_pool, FMap.smul_dom, he, Finset.map_empty]
    simp
  | done hRen =>
    obtain ⟨-, -, π, hπ, -, e⟩ := hRen
    exact ⟨π, hπ, congrArg Prod.snd e, fun _ => congrArg Prod.fst e⟩

end FF

section Law

variable {P₁ Q₁ P₂ Q₂ : Fml} {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X}
  {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem LeS.fork_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    LeSRev M sem (fun _ => ∅) D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p := by
  refine ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSo hF => ?_⟩
  have hKU := hSt.known (c := forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
    (hs.supports.mono (Finset.coe_subset.2 hD))
  have hKV := hSt.known (c := forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b)
    (hs'.supports.mono (Finset.coe_subset.2 hD))
  exact PoolLe.of_isim_ren hE hsem (ff_isim hW hE hsem hKU.env) hKV (fun _ _ _ h => FFRel.same h)
    (FFRel.start (Finset.Subset.refl _) (Finset.Subset.refl _) hKU
      (GoodRev.sound (u := (D₁, Cfg.one T t _ p o, q))
        (good_one_of_safeDRev hs' hD hSo (fits_one_iff.1 hF))))

end Law

end LawRuns.SC.Pool.Proofs

end SSA

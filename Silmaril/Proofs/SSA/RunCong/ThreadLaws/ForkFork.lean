module

public import Silmaril.Proofs.SSA.RunCong.ThreadLaws.Common
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkForkR.Thms

/-!
Adaptations of Krishnaswami’s PoolLawForkFork and PoolLawForkForkR.
Observe the reversed fork’s first step before splitting the next child.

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

section FF

variable [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {t : 𝔸} {P₁ Q₁ P₂ Q₂ : Fml}
  {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X} {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

/-- The pool that forks `a` then `b`, and the pool that forks `b` then `a`, along a run of the first:
before the first `fork`; between the two, when the second pool has forked both, with a name `b'`
that the first pool, renamed, has not; and after the second, when the pools are the same up to a
renaming. -/
private inductive FFRun (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (D₀ : Finset 𝔸) (t : 𝔸) (P₁ Q₁ P₂ Q₂ : Fml)
    (k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X) (r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the first `fork` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} {p : Part 𝔸 W Fml} :
      D' ⊆ D → D₀ ⊆ D →
      Known E D (⟨T, FMap.single t
        (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b, p), tk, out, rest⟩ :
          Cfg 𝔸 S W Fml X) q →
      Sound M sem E (D', ⟨T, FMap.single t
        (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩, q) →
      FFRun M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r 2
        (D, ⟨T, FMap.single t
          (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b, p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t
          (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩, q)
  /-- between the two -/
  | mid {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X}
      {q : E.Q} {a b' : 𝔸} {pp pp' pc ps : Part 𝔸 W Fml} :
      FreshRel E D₀ {b'} u (D, σ, q) → D' ⊆ D →
      FJThr b' t Q₂ (forkN P₂ Q₂ k₂ fun b => r a b) (r a b') k₂ pp pp' pc ps σ τ →
      pc ∈ sem P₂ → Fits sem τ (E.part q) →
      FFRun M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r 1 u (D', τ, q)
  /-- after the second -/
  | done {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : RenRel E D₀ u v →
      FFRun M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r 0 u v

private theorem ff_isim_sound (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named D₀) :
    (sys M sem E).ISim (sys M sem E) (FFRun M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r) where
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
        -- the splits of the second pool
        obtain ⟨hP₂, pc₂, pp₂, hpc₂, hj₂⟩ :=
          not_thrFault_fork (hsV.thread (FMap.val_single_self _ _)).1
        obtain ⟨e₀, -, hpe⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
        rw [Cfg.part_thr_of ht₀] at hpe
        have hpb' : p.2.1.val b' = none :=
          hdl_none_of_sub (Sub.of_join_left hpe) (FMap.not_mem_dom_iff.1 hb'h)
        obtain ⟨pp₂', hj₄⟩ : ∃ x, Join pp₂ (hdl W b' Q₂) x := ⟨_, join_hdl_of_not_mem Q₂
          (FMap.not_mem_dom_iff.2 (hdl_none_of_sub ⟨pc₂, hj₂⟩ hpb'))⟩
        -- the two steps of the second pool
        have htτ₀ : (⟨T, FMap.single s
            (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩ :
            Cfg 𝔸 S W Fml X).pool.val s = some (_, p) := FMap.val_single_self _ _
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
        obtain ⟨z₁, hF₁, ez₁, er₁⟩ := hFτ₀.fork htτ₀ hj₂ hb'p (FMap.not_mem_dom_iff.2 houtb')
          hTb' hj₄ hb'r k₂ (forkN P₁ Q₁ k₁ fun a => r a b')
        -- Only this parent, reached with the chosen fresh id, is needed.
        obtain ⟨-, pc₁', ppV, hpc₁', hj₅⟩ :=
          not_thrFault_fork ((hsV.step e1).thread (FMap.val_insert_self _ _ _)).1
        have hy := join_hdl_of_not_mem Q₂ (FMap.not_mem_dom_iff.2 hpb')
        obtain ⟨bc, hbc, hbc'⟩ := join_assoc hj₂ hy
        obtain rfl : pp₂' = bc := join_func hj₄ hbc
        obtain rfl : pc₁ = pc₁' := hP₁ _ pc₁ pc₁' hpc₁ hpc₁'
          (Sub.trans (Sub.of_join_left hj₁) (Sub.of_join_left hy))
          (Sub.trans (Sub.of_join_left hj₅) (Sub.of_join_right hbc'))
        obtain ⟨pp, ppV', hj₆, hsplit, hhd⟩ := ff_split hj₁ hja hj₂ hj₄ hj₅ hpb' hab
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
        refine Or.inl ⟨1, _, _, e1, Relation.ReflTransGen.single e2, FFRun.mid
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
          refine Or.inr ⟨0, by decide, FFRun.done ⟨hD₀', hKu', FinPerm.swap b b' * π',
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
            FFRun.mid hFr' hsub hM' hpc (hstepτ.fits ⟨z', hFτ⟩)⟩
    | @done _ _ hRen =>
      obtain ⟨v', hv', hR'⟩ := (ren_sim (M := M) hW hE hsem hN).step u w u' hRen hstep
      exact Or.inl ⟨0, v', v', hv', Relation.ReflTransGen.refl, FFRun.done hR'⟩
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
      exact ⟨2, acc, _, hmv, id, FFRun.start hsub (hD₀.trans hDD) hK'
        (hsV.move hmv)⟩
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
          exact hd.mono_right (Finset.union_subset_union_left hD)), hacc, FFRun.mid hFr' (by
          rw [← ez]
          exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)) hM' hpc
          ⟨z₂', hF₂'⟩⟩
    | @done _ _ hRen =>
      obtain ⟨b₁, v', hv', hb, hR'⟩ :=
        (ren_sim (M := M) hW hE hsem hN).move u w acc u' hRen hmove
      exact ⟨0, b₁, v', hv', hb, FFRun.done hR'⟩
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

private theorem FFRun.same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FFRun M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r n u v) :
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

private theorem FFRun.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named D₀) {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FFRun M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r n u v) (hG : Sound M sem E u)
    (hK' : Known E v.1 v.2.1 v.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v' := by
  cases h with
  | start hD hD₀ hK hsV =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    rcases hw.kind with e | e | ⟨k, e⟩ <;> cases e
  | @mid u D D' σ τ q a b' pp pp' pc ps hFr hD hM hpc hfit =>
    obtain ⟨-, -, π, hπ, -, e⟩ := hFr
    have eσ : σ = π • u.2.1 :=
      congrArg (fun x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q => x.2.1) e
    have h1 := hM.thr_s
    rw [eσ, Cfg.smul_pool, FMap.smul_val] at h1
    cases hv : u.2.1.pool.val (π⁻¹ t) with
    | none =>
      rw [hv] at h1
      cases h1
    | some x =>
      obtain ⟨c₀, p₀⟩ := x
      rw [hv] at h1
      have e₁ : π • c₀ = forkN P₂ Q₂ k₂ fun b => r a b :=
        congrArg Prod.fst (Option.some.inj h1)
      obtain ⟨a', κ', rfl, hk⟩ := node_of_smul_node e₁
      obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd hv
      rcases hw.kind with e | e | ⟨k, e⟩ <;> rw [hk] at e <;> cases e
  | done hRen =>
    obtain ⟨-, -, π, hπ, hsub, e⟩ := hRen
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨D', σ', q'⟩ := v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (π • σ, π • q) from e)
    refine ⟨_, Relation.ReflTransGen.refl, ?_,
      dead_names hW hE hsem hK' (dead_smul hE hsem hN hπ hd)⟩
    show (π • σ).pool.dom ≠ ∅
    rw [Cfg.smul_pool, FMap.smul_dom]
    exact fun e => hne (Finset.map_eq_empty.1 e)

end FF

variable {P₁ Q₁ P₂ Q₂ : Fml} {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X}
  {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem RunLaw.fork_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    (hs : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hs' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    LeR M sem (fun _ => ∅) D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p := by
  refine RunLaw.of_valid_pools hW hs hs' fun E _ D₁ q t T o _ _ hK hK' hv hv' => ?_
  have init := FFRun.start (Finset.Subset.refl D₁) (Finset.Subset.refl D₁) hK hv'.sound
  have sim := ff_isim_sound (t := t) (P₁ := P₁) (Q₁ := Q₁) (P₂ := P₂) (Q₂ := Q₂)
    (k₁ := k₁) (k₂ := k₂) (r := r) hW hE hsem hK.env
  refine ⟨PoolLe.of_isim_ren hE hsem sim hK' (fun _ _ _ h => h.same) init, ?_⟩
  exact stuck_of_isim_ren hW hE hsem sim
    (fun _ _ _ h => by
      obtain ⟨π, hπ, e, -⟩ := h.same
      exact ⟨π, hπ, e⟩)
    (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hK.env hGu hKv hne hd)
    init hK hK' hv.sound hv'.sound

end SSA.Pool

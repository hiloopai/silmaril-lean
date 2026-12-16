module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFork.Thms
public import Silmaril.Proofs.SSA.Refinement.Reorder.Ready

/-! Adapted from Neel Krishnaswami’s SC `PoolLawForkFork`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {t : 𝔸} {P₁ Q₁ P₂ Q₂ : Fml}
  {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X} {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

inductive Flip (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Pool.Env 𝔸 W Fml X)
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
      Ready M sem E t (D', ⟨T, FMap.single t
        (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩, q) →
      Flip M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r 2
        (D, ⟨T, FMap.single t
          (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b, p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t
          (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩, q)
  | resume {n u v} :
      FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r n u v →
      Flip M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r n u v

theorem flip_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named D₀) :
    (sys M sem E).ISim (sys M sem E) (Flip M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r) where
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
        have hFτ₀ : FitsAt sem (⟨T, FMap.single s
            (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p), tk, out, rest⟩ :
            Cfg 𝔸 S W Fml X) (E.part q) z := (prel_one T s _ _ p tk out rest).fitsAt hF
        -- the splits of the second pool
        obtain ⟨hP₂, pc₂, pp₂, hpc₂, hj₂, -⟩ := (hsV.head hFτ₀ htτ₀).fork P₂ Q₂ _ rfl
        obtain ⟨e₀, -, hpe⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht₀))
        rw [Cfg.part_thr_of ht₀] at hpe
        have hpb' : p.2.1.val b' = none :=
          hdl_none_of_sub (Sub.of_join_left hpe) (FMap.not_mem_dom_iff.1 hb'h)
        obtain ⟨pp₂', hj₄⟩ : ∃ x, Join pp₂ (hdl W b' Q₂) x := ⟨_, join_hdl_of_not_mem Q₂
          (FMap.not_mem_dom_iff.2 (hdl_none_of_sub ⟨pc₂, hj₂⟩ hpb'))⟩
        have hb'p : b' ∉ (FMap.single s
            (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b, p)).dom :=
          FMap.not_mem_dom_iff.2 (by simp [hb't])
        have step1 := Step.fork (M := M) (sem := sem) (g := E.part q) htτ₀ hP₂ hpc₂ hj₂ hb'p
          (FMap.not_mem_dom_iff.2 houtb') (TAct.fork b' Q₂ hTb' hj₄) hFτ₀.prod hb'r
        have e1 := EStep.mk (D := D') hFτ₀ step1 (Finset.disjoint_singleton_left.2 fun h =>
          (Finset.mem_union.1 h).elim (fun h => hb'D (hD h)) hb'z)
        obtain ⟨z₁, hF₁, ez₁, er₁⟩ := hFτ₀.fork htτ₀ hj₂ hb'p (FMap.not_mem_dom_iff.2 houtb')
          hTb' hj₄ hb'r k₂ (forkN P₁ Q₁ k₁ fun a => r a b')
        have atSecond := (hsV.reach hW (Sys.Reach.step e1)).head hF₁ (FMap.val_insert_self _ _ _)
        obtain ⟨-, pc₁', ppV, hpc₁', hj₅, -⟩ := atSecond.fork P₁ Q₁ _ rfl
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
        refine Or.inl ⟨1, _, _, e1, Relation.ReflTransGen.single e2, .resume (FFRel.mid
          (D := D ∪ {a} ∪ supp z.1 ∪ {b'})
          ⟨hD₀.trans (Finset.subset_union_left.trans Finset.subset_union_left), hK', 1,
            fun _ _ => rfl, ?_, ?_⟩ ?_
          (FJThr.start2 (cL := forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) hb't hab hTb'
            htkb' houtb' hsplit hhd) hpc₂ (step2.fits ⟨z₁, hF₁⟩))⟩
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
    | resume rel =>
      rcases (ff_isim hW hE hsem hN).step n u w u' rel hstep with ⟨m, x, y, st, path, h⟩ | ⟨m, lt, h⟩
      · exact .inl ⟨m, x, y, st, path, .resume h⟩
      · exact .inr ⟨m, lt, .resume h⟩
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
      exact ⟨2, acc, _, hmv, id, Flip.start hsub (hD₀.trans hDD) hK'
        (hsV.reach hW (Sys.Reach.move hmv))⟩
    | resume rel =>
      obtain ⟨m, b, x, mv, mark, h⟩ := (ff_isim hW hE hsem hN).move n u w acc u' rel hmove
      exact ⟨m, b, x, mv, mark, .resume h⟩
  bot n u w hR hb := by
    cases hR with
    | start hD hD₀ hK hsV => exact (one_not_atBot hb).elim
    | resume rel => exact (ff_isim hW hE hsem hN).bot n u w rel hb

theorem Flip.same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Flip M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r n u v) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) ∧ v.2.2 = π • u.2.2 ∧
      (u.2.1.pool.dom = ∅ → v.2.1 = π • u.2.1) := by
  cases h with
  | start hD hD₀ hK hsV =>
    exact ⟨1, fun _ _ => rfl, (one_smul _ _).symm, fun he =>
      absurd (Finset.mem_singleton_self t) (by
        rw [show ({t} : Finset 𝔸) = ∅ from he]
        simp)⟩
  | resume rel => exact rel.same

end SSA.Refinement.Reorder.Proofs

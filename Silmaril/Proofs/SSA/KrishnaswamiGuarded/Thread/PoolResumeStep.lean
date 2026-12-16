module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolBeside.Thms

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolReplace.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolResumeStep.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

section Tr

variable {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q q' : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
  {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}

omit [Nominal 𝔸 Z] in
theorem proof_rsplit_step (hW : NomSepAlg.W1 𝔸 W)
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hret : ∀ y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hthr : ∀ c p, σ₂.pool.val s = some (c, p) →
      (∀ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y),
        c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none) ∧ Supports (↑D : Set 𝔸) c) :
    ∃ σ₁' ρ₁' σ₂' g₁',
      (W3r M sem E d).joined.step (D, σ₁, (σ₂, g₁, q))
        (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q) (D ∪ N ∪ supp z.1, ρ₁', (σ₂', g₁', q)) ∧
      (s ∈ σ₁.pool.dom → σ₂' = σ₂) ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ B ∧
      σ₁'.pool.dom ⊆ σ₁.pool.dom ∪ B := by
  have hfit' : Fits sem σ' (E.part q) := hs.fits ⟨z, hF⟩
  have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
  obtain ⟨⟨c, p⟩, hsc⟩ := FMap.mem_dom_iff.1 hs.mem_pool
  rcases hsp.pool.cases hsc with ⟨hs₁, -⟩ | ⟨hs₂, hs₁n⟩
  · -- a thread of the first pool
    obtain ⟨a, ha, hca⟩ := hP.thr' hs₁
    have hnr : ∀ y, a ≠ Tree.ret y := fun y e => hret y p (e ▸ ha)
    obtain ⟨ρ₁', hs', hsp'⟩ := hs.split_left hsp hside hF hs₁
    obtain ⟨σ₁', hsZ, hP'⟩ := hs'.rel hP.flip (fun c₀ a₀ p₀ hc₀ ha₀ hcb => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hc₀.symm.trans hs₁))
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ha₀.symm.trans ha))
      rw [show c₀ = Tree.bind a₀ d from hca] at hcb ⊢
      exact (head_cont d (fun e => hcb (by rw [e, Tree.bot_bind])) hnr).flip)
    exact ⟨σ₁', ρ₁', σ₂, g₁, Or.inl (EStep.mk hF₁ hsZ hd), hP'.flip,
      JRel.mk hsp' hside hfit' (Finset.Subset.refl _)
        (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
      fun _ => rfl, Finset.subset_union_left, hsZ.pool_dom⟩
  · -- a thread of the pool beside `E`
    obtain ⟨hnf, hsup⟩ := hthr c p hs₂
    obtain ⟨σ₂', g₁', l, ρ₁', hb, hside', hmv, hsp'⟩ :=
      hs.split_right_of hW hsp hside hF hnf hsup (hd.mono_right Finset.subset_union_left) hs₂
    obtain ⟨l', σ₁', hmZ, hP', hl⟩ := hmv.rel hP.flip
    obtain ⟨z', hF'⟩ := hfit'
    refine ⟨σ₁', ρ₁', σ₂', g₁', Or.inr (EMove.mk hF₁ (RsThr.thr hl.flip (BsThr.mk hb hside')) hmZ
        ⟨z', hP'.fitsAt (hsp'.fitsAt_left hside' hF')⟩ hd), hP'.flip,
      JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _)
        (hb.ids.trans ((Finset.union_subset_union_left hids).trans Finset.subset_union_left)),
      fun hm => ?_, hb.ids_new, ?_⟩
    · rw [← hP.pool.dom_eq] at hm
      exact (FMap.not_mem_dom_iff.2 hs₁n hm).elim
    · rw [hmZ.ids.1]
      exact Finset.subset_union_left

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_rsplit_move {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hmE : E.move q B N l acc q') (hmv : Move sem σ (E.part q) l σ' (E.part q'))
    (hfit' : Fits sem σ' (E.part q')) (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁',
      (W3r M sem E d).joined.move (D, σ₁, (σ₂, g₁, q)) acc
        (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q')) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q') (D ∪ N ∪ supp z.1, ρ₁', (σ₂', g₁', q')) ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∧ σ₁'.pool = σ₁.pool := by
  have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
  have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D ∪ N ∪ supp z.1 :=
    hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  rcases hmv.split_env hfit' hsp hside with
    ⟨ρ₁', g₁', hsp', hside', hmv₁, hnew⟩ | ⟨s, x, r, r', rfl, ho₂, hr, hj, hsp', hside'⟩
  · obtain ⟨l', σ₁', hmZ, hP', hl⟩ := hmv₁.rel hP.flip
    obtain ⟨z', hF'⟩ := hfit'
    exact ⟨σ₁', ρ₁', σ₂, g₁',
      EMove.mk hF₁ ⟨l, hl.flip, BsEnv.env hmE hnew hmv.ok hside'⟩ hmZ
        ⟨z', hP'.fitsAt (hsp'.fitsAt_left hside' hF')⟩ hd, hP'.flip,
      JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) hids', Finset.Subset.refl _,
      hmZ.ids.1⟩
  · exact ⟨σ₁, ρ₁, (σ₂.dropOut s).dropTok s, g₁,
      EMove.mk hF₁ ⟨.quiet, .quiet, BsEnv.take hmE ho₂ hr hj hside'⟩ (Move.quiet rfl)
        ⟨z, hF₁⟩ hd, hP,
      JRel.mk hsp' hside' hfit' (Finset.Subset.refl _)
        ((Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans
          hids'),
      Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _), rfl⟩

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_rsplit_ret {y : Z} {p : Part 𝔸 W Fml}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hz : supp z.1 ⊆ D) (hsD : s ∈ D) (hs : σ₁.pool.val s = some (Tree.ret y, p)) :
    ∃ g₁', (W3r M sem E d).joined.step (D, σ₁, (σ₂, g₁, q))
        (D, (σ₁.dropThr s).putOut s y p, (σ₂, g₁, q)) ∧
      (W3r M sem E d).joined.step (D, (σ₁.dropThr s).putOut s y p, (σ₂, g₁, q))
        (D, (σ₁.dropThr s).dropTok s, ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s), g₁', q)) ∧
      PRel (Cont d) NoRes ((σ₁.dropThr s).dropTok s) ((ρ₁.dropThr s).dropTok s) ∧
      JRel sem E (D, σ, q)
        (D, (ρ₁.dropThr s).dropTok s, ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s), g₁', q)) := by
  obtain ⟨g₁', ha, hb, hP', hsp', hside'⟩ := resume_norm (M := M) D hP hsp hside hF hs
  have e : D ∪ ∅ ∪ supp z.1 = D := by
    rw [Finset.union_empty, Finset.union_eq_left.2 hz]
  rw [e] at ha
  rw [e, e] at hb
  refine ⟨g₁', Or.inl ha, Or.inr hb, hP', JRel.mk hsp' hside' ⟨z, hF⟩ (Finset.Subset.refl _) ?_⟩
  intro a ha'
  simp only [Cfg.setThr, Cfg.putTok, FMap.dom_insert, Finset.mem_union,
    Finset.mem_insert] at ha'
  rcases ha' with (rfl | ha') | ha'
  · exact hsD
  · exact hids (Finset.mem_union_left _ ha')
  · exact hids (Finset.mem_union_right _ ha')

end Tr

section Start

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
  {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}

omit [Nominal 𝔸 Z] in
theorem proof_resume_start {c : Tree (thrSigF 𝔸 Fml S).R Z} (hK : Start E D T t p o q)
    (hc : Supports (↑D : Set 𝔸) (Tree.bind c d))
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    ∃ (σ₂ : Cfg 𝔸 S W Fml Y) (g₁ : Part 𝔸 W Fml), Supports (↑D : Set 𝔸) σ₂ ∧
      BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ ∧ σ₂.pool.dom ∪ σ₂.out.dom = ∅ ∧
      Fits sem (Cfg.one T t c p o) g₁ ∧
      PRel (Cont d) NoRes (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c d) p o) ∧
      Split (Cfg.one T t (Tree.bind c d) p o) (Cfg.one T t (Tree.bind c d) p o) σ₂ := by
  have ht : (Cfg.one T t (Tree.bind c d) p o : Cfg 𝔸 S W Fml Y).pool.val t =
      some (Tree.bind c d, p) := FMap.val_single_self _ _
  have hk : (Cfg.one T t (Tree.bind c d) p o : Cfg 𝔸 S W Fml Y).tok.val t = o :=
    tokOne_val_self t o
  obtain ⟨g₁, hside, hfit₁, hrest⟩ := replace_start ht hF
  simp only [hk] at hfit₁ hrest
  have e : (Cfg.one T t (Tree.bind c d) p o).setThr t (Tree.bind c d) p =
      Cfg.one T t (Tree.bind c d) p o := by
    have e₁ : (FMap.single t (Tree.bind c d, p)).insert t (Tree.bind c d, p) =
        FMap.single t (Tree.bind c d, p) :=
      FMap.ext_val (funext fun a => by
        by_cases ha : a = t
        · subst ha
          simp
        · simp [ha])
    simp [Cfg.one, Cfg.setThr, e₁]
  have hsp := (hrest (Tree.bind c d)).1
  rw [e] at hsp
  have hP : PRel (Cont d) NoRes (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c d) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  have hK₁ : Known E D (Cfg.one T t (Tree.bind c d) p o) q := hK.known hc
  refine ⟨_, g₁, Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK₁.pool (Finset.mem_coe.2 hK.id)) (Finset.mem_coe.2 hK.id))
      Tbl.supports_nil, hside, ?_, hP.fits_iff.1 hfit₁, hP, hsp⟩
  ext a
  simp [Cfg.one, Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase]

end Start

end Pool

end SSA

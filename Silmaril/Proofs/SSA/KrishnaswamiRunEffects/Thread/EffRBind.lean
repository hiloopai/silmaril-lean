module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRBind.lean
   Revision 94785256fc1e5de0db30162f6e0627b0279c56d8. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

section Inv

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {D₀ : Finset 𝔸}

namespace NbC

variable {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q q' : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
  {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}

theorem proof_estep (hW : NomSepAlg.W1 𝔸 W)
    (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁)
    (hnr : ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hF : FitsAt sem σ (E.part q) z) (hst : Step M sem σ (E.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁', NbC M sem E d Mid Sp t D₀ (D ∪ N ∪ supp z.1) σ' q σ₁' ρ₁' σ₂' g₁' ∧
      (s ∈ σ₁.pool.dom → σ₂' = σ₂) ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ B ∧
      σ₁'.pool.dom ⊆ σ₁.pool.dom ∪ B := by
  have hstep : (sys M sem E).step (D, σ, q) (D ∪ N ∪ supp z.1, σ', q) := EStep.mk hF hst hd
  obtain ⟨-, hsp, hside, -, -, hids⟩ := hC.jl.inv
  have htB : t ∉ B := fun h => Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hC.id)
  obtain ⟨σ₁', ρ₁n, σ₂', g₁', hv, hPn, hJn, hl, hi, hdom⟩ :=
    rsplit_step hW hC.left hsp hside hids hF hst hd (fun y p => hnr s y p)
      fun c p h => thr_ok hC.sound (hsp.pool.right h)
  exact ⟨σ₁', ρ₁n, σ₂', g₁',
    ⟨hC.sub.trans (Finset.subset_union_left.trans Finset.subset_union_left), hPn, hJn,
      hC.valid.tr (resume_tr (Or.inl hv)), hC.free.tr (resume_tr (Or.inl hv)),
      hC.sound.step hstep, hC.known.step hW hstep,
      Finset.mem_union_left _ (Finset.mem_union_left _ hC.id), fun ht => by
        rw [hst.tok_of htB ht]
        exact hC.stop ((Finset.mem_union.1 (hst.pool_dom ht)).resolve_right htB)⟩,
    hl, hi, hdom⟩

theorem proof_emove (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁)
    {l : MvLbl 𝔸 W Fml Y} {acc : Bool} (hF : FitsAt sem σ (E.part q) z)
    (hmE : E.move q B N l acc q') (hmv : Move sem σ (E.part q) l σ' (E.part q'))
    (hfit' : Fits sem σ' (E.part q')) (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁', NbC M sem E d Mid Sp t D₀ (D ∪ N ∪ supp z.1) σ' q' σ₁' ρ₁' σ₂' g₁' ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∧ σ₁'.pool = σ₁.pool := by
  have hmove : (sys M sem E).move (D, σ, q) acc (D ∪ N ∪ supp z.1, σ', q') :=
    EMove.mk hF hmE hmv hfit' hd
  obtain ⟨-, hsp, hside, -, -, hids⟩ := hC.jl.inv
  obtain ⟨σ₁', ρ₁n, σ₂', g₁', hv, hPn, hJn, hi, hpool⟩ :=
    rsplit_move (M := M) hC.left hsp hside hids hF hmE hmv hfit' hd
  exact ⟨σ₁', ρ₁n, σ₂', g₁',
    ⟨hC.sub.trans (Finset.subset_union_left.trans Finset.subset_union_left), hPn, hJn,
      hC.valid.tr (resume_tr (Or.inr ⟨acc, hv⟩)), hC.free.tr (resume_tr (Or.inr ⟨acc, hv⟩)),
      hC.sound.move hmove, hC.known.move hmove,
      Finset.mem_union_left _ (Finset.mem_union_left _ hC.id), fun ht => by
        rw [hmv.ids.1] at ht
        rw [hmv.tok_of hF.out ht]
        exact hC.stop ht⟩,
    hi, hpool⟩

theorem proof_dead (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁)
    (hnr : ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hd : (sys M sem E).Dead (D, σ, q)) :
    (sys M sem (E.resume M sem d fun _ => False)).Dead (D, σ₁, (σ₂, g₁, q)) := by
  obtain ⟨-, hsp, -, -, -, -⟩ := hC.jl.inv
  rw [sys_resume]
  refine ⟨fun hb => hd.1 (hsp.atBot_iff.2 (Or.inl ?_)), fun v' ht => ?_⟩
  · obtain ⟨s, p, hs⟩ := (show σ₁.AtBot from hb)
    obtain ⟨c, hc, hbc⟩ := hC.left.thr hs
    refine ⟨s, p, ?_⟩
    rw [hc, show c = Tree.bind ⊥ d from hbc, Tree.bot_bind]
  · rcases Sys3.apart_tr_iff.1 ht with hs | ⟨acc, hm⟩
    · obtain ⟨u', -, hu', -⟩ :=
        rmerge_step (v := (D, σ₁, (σ₂, g₁, q))) hW hM hC.left hC.jl hnr hs
      exact hd.2 u' (Or.inl hu')
    · obtain ⟨acc', u', -, hu', -⟩ :=
        rmerge_move (v := (D, σ₁, (σ₂, g₁, q))) hW hM hC.left hC.jl hm
      exact hd.2 u' (Or.inr ⟨acc', hu'⟩)

end NbC

variable {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

theorem NbC.proof_noret_gone {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}
    (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁) (ht : t ∉ σ₁.pool.dom) :
    ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p) :=
  fun _ _ _ e => ht (FMap.mem_dom_of_eq_some ((hC.valid.ret_id e) ▸ e))

section Tr

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hk : ∀ D z r, D₀ ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D →
    NbR M sem Sp D (d z) r)

include hW hM hE hI hsem hk

theorem NbC.proof_switch {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}
    (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁)
    (he : σ₂.pool.dom ∪ σ₂.out.dom = ∅) {y : Z} {r : Part 𝔸 W Fml}
    (hs : σ₁.pool.val t = some (Tree.ret y, r)) : NbI M sem E d Mid Sp t D₀ (D, σ, q) := by
  obtain ⟨-, hsp, hside, hfit, -, hids⟩ := hC.jl.inv
  obtain ⟨z, hF⟩ := hfit
  have hz : supp z.1 ⊆ D := hC.known.supp_whole hF
  -- the thread returns, and its result goes on
  obtain ⟨g₁', ha, hb₂, hP₂, hJ₂⟩ :=
    rsplit_ret (M := M) hC.left hsp hside hids hF hz hC.id hs
  have hA₁ := hC.valid.tr (resume_tr (Or.inl ha))
  have hmid : (y, r) ∈ Mid D := (hA₁.here.2.out t y r (by simp [Cfg.putOut])).2
  have hsupy : Supports (↑D : Set 𝔸) (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R Z) :=
    hC.valid.here.1.sup t _ r hs
  have hA₂ := hA₁.tr (resume_tr (Or.inl hb₂))
  have hfr₂ := (hC.free.tr (resume_tr (Or.inl ha))).tr (resume_tr (Or.inl hb₂))
  obtain ⟨c, hc, hbc⟩ := hC.left.thr hs
  obtain rfl : c = d y := by
    rw [show c = Tree.bind (Tree.ret y) d from hbc, Tree.ret_bind]
  have hσt : σ.pool.val t = some (d y, r) := hsp.pool.left hc
  have hSp : StopOk sem Sp (σ.tok.val t) := hC.stop (FMap.mem_dom_of_eq_some hσt)
  -- the second reading
  obtain ⟨g₂, hJB, hSB, hFB⟩ := hC.known.split_at hW hM hE hI hsem ⟨z, hF⟩ hσt
  have hn := hk D y r hC.sub hsupy hmid
  have hfrB : (sys M sem (E.beside M sem fun _ => False)).Always
      (Free M sem (E.beside M sem fun _ => False))
      (D, Cfg.one σ.toTbl t (d y) r (σ.tok.val t),
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₂, q)) := by
    rintro ⟨D₂, τ, x⟩ hr₂ hne₂ hd₂
    exact nbR_iff.1 hn _ D _ t σ.toTbl (σ.tok.val t) (Finset.Subset.refl _) hSB hSp hFB x
      ⟨D₂, τ, hr₂, hne₂, hd₂⟩
  have hto : t ∉ σ.out.dom := fun hm =>
    Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hσt) hm
  refine NbI.after ⟨hC.sub, hP₂, hJ₂, hA₂, hfr₂, hC.sound, hC.known, hC.id, hC.stop⟩
    (by simp [Cfg.dropThr, Cfg.dropTok]) hJB hfrB (Finset.disjoint_left.2 fun x hx hx' => ?_)
  have hxt : x = t := by
    have h1 : x = t ∨ x ∈ σ₂.pool.dom ∪ σ₂.out.dom := by
      simp only [Cfg.setThr, Cfg.putTok, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert] at hx ⊢
      tauto
    rcases h1 with h | h
    · exact h
    · rw [he] at h
      exact absurd h (Finset.notMem_empty x)
  subst hxt
  rcases Finset.mem_union.1 hx' with h | h
  · simp [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl] at h
  · have h' : x ∈ σ.out.dom := by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl] using h
    exact hto h'

theorem NbC.proof_inv {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}
    (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁)
    (he : σ₂.pool.dom ∪ σ₂.out.dom = ∅) : NbI M sem E d Mid Sp t D₀ (D, σ, q) := by
  by_cases hret : ∃ s y p, σ₁.pool.val s = some (Tree.ret y, p)
  · obtain ⟨s, y, r, hs⟩ := hret
    obtain rfl : s = t := hC.valid.ret_id hs
    exact hC.proof_switch hW hM hE hI hsem hk he hs
  · exact NbI.before hC (fun s y p e => hret ⟨s, y, p, e⟩) he

theorem NbI.proof_tr (h : NbI M sem E d Mid Sp t D₀ u) (ht : (sys M sem E).tr u u') :
    NbI M sem E d Mid Sp t D₀ u' := by
  cases h with
  | @before D σ q σ₁ ρ₁ σ₂ g₁ hC hnr he =>
    obtain ⟨-, hsp, -, -, -, -⟩ := hC.jl.inv
    rcases ht with hs | ⟨acc, hm⟩
    · cases hs with
      | @mk _ _ σ' _ s B N z hF hst hd =>
        obtain ⟨σ₁', ρ₁', σ₂', g₁', hC', hl, -, -⟩ := hC.proof_estep hW hnr hF hst hd
        have hs₁ : s ∈ σ₁.pool.dom := by
          obtain ⟨e, hse⟩ := FMap.mem_dom_iff.1 hst.mem_pool
          rcases hsp.pool.cases hse with ⟨h, -⟩ | ⟨h, -⟩
          · rw [← hC.left.pool.dom_eq]
            exact FMap.mem_dom_of_eq_some h
          · have : s ∈ σ₂.pool.dom ∪ σ₂.out.dom :=
              Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h)
            rw [he] at this
            exact absurd this (Finset.notMem_empty s)
        exact hC'.proof_inv hW hM hE hI hsem hk (by rw [hl hs₁]; exact he)
    · cases hm with
      | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit hd =>
        obtain ⟨σ₁', ρ₁', σ₂', g₁', hC', hi, hpool⟩ := hC.proof_emove hF hmE hmv hfit hd
        exact NbI.before hC' (by rw [hpool]; exact hnr)
          (Finset.subset_empty.1 (he ▸ hi))
  | @after D σ q σ₁ ρ₁ σ₂ τ₁ τ₂ g₁ g₂ hC htn hJB hB hdj =>
    have hnr := hC.proof_noret_gone htn
    obtain ⟨-, hspA, -, -, -, hidsA⟩ := hC.jl.inv
    obtain ⟨-, hspB, hsideB, -, -, hidsB⟩ := hJB.inv
    rcases ht with hs | ⟨acc, hm⟩
    · cases hs with
      | @mk _ _ σ' _ s B N z hF hst hd =>
        obtain ⟨σ₁', ρ₁', σ₂', g₁', hC', hlA, hiA, hdom⟩ := hC.proof_estep hW hnr hF hst hd
        obtain ⟨τ₁', τ₂', g₂', hvB, hJB', hlB, hiB⟩ :=
          split_step hW hspB hsideB hidsB hF hst hd
            fun c p h => NbC.thr_ok hC.sound (hspB.pool.right h)
        have htB : t ∉ B := fun h =>
          Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hC.id)
        have hBD : ∀ x ∈ B, x ∉ D := fun x hx hxD =>
          Finset.disjoint_left.1 hd hx (Finset.mem_union_left _ hxD)
        obtain ⟨e, hse⟩ := FMap.mem_dom_iff.1 hst.mem_pool
        refine NbI.after hC' (fun hm => (Finset.mem_union.1 (hdom hm)).elim htn htB) hJB'
          (hB.tr (beside_tr (Or.inl hvB))) (Finset.disjoint_left.2 fun x hx hx' => ?_)
        rcases hspA.left_or_left hspB hdj hse with h | h
        · have hs₁ : s ∈ σ₁.pool.dom := by
            rw [← hC.left.pool.dom_eq]
            exact FMap.mem_dom_of_eq_some h
          rw [hlA hs₁] at hx
          rcases Finset.mem_union.1 (hiB hx') with hx'' | hxB
          · exact Finset.disjoint_left.1 hdj hx hx''
          · exact hBD x hxB (hidsA hx)
        · rw [hlB (FMap.mem_dom_of_eq_some h)] at hx'
          rcases Finset.mem_union.1 (hiA hx) with hx'' | hxB
          · exact Finset.disjoint_left.1 hdj hx'' hx'
          · exact hBD x hxB (hidsB hx')
    · cases hm with
      | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit hd =>
        obtain ⟨σ₁', ρ₁', σ₂', g₁', hC', hiA, hpool⟩ := hC.proof_emove hF hmE hmv hfit hd
        obtain ⟨τ₁', τ₂', g₂', hvB, hJB', hiB⟩ :=
          split_move (M := M) hspB hsideB hidsB hF hmE hmv hfit hd
        exact NbI.after hC' (by rw [hpool]; exact htn) hJB'
          (hB.tr (beside_tr (Or.inr ⟨acc, hvB⟩)))
          (Finset.disjoint_of_subset_left hiA (Finset.disjoint_of_subset_right hiB hdj))

theorem NbI.proof_reach (h : NbI M sem E d Mid Sp t D₀ u) (hr : (sys M sem E).Reach u u') :
    NbI M sem E d Mid Sp t D₀ u' := by
  induction hr with
  | refl => exact h
  | tail _ ht ih => exact ih.proof_tr hW hM hE hI hsem hk ht

omit hE hI hsem hk in
theorem NbI.proof_not_dead (h : NbI M sem E d Mid Sp t D₀ u) (hne : u.2.1.pool.dom ≠ ∅) :
    ¬ (sys M sem E).Dead u := by
  intro hdead
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, hae⟩ := FMap.mem_dom_iff.1 ha
  cases h with
  | @before D σ q σ₁ ρ₁ σ₂ g₁ hC hnr he =>
    obtain ⟨-, hsp, -, -, -, -⟩ := hC.jl.inv
    refine hC.free.here (fun h0 => ?_) (hC.proof_dead hW hM hnr hdead)
    rcases hsp.pool.cases hae with ⟨h, -⟩ | ⟨h, -⟩
    · have : a ∈ σ₁.pool.dom := by
        rw [← hC.left.pool.dom_eq]
        exact FMap.mem_dom_of_eq_some h
      rw [h0] at this
      exact Finset.notMem_empty a this
    · have : a ∈ σ₂.pool.dom ∪ σ₂.out.dom :=
        Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h)
      rw [he] at this
      exact Finset.notMem_empty a this
  | @after D σ q σ₁ ρ₁ σ₂ τ₁ τ₂ g₁ g₂ hC htn hJB hB hdj =>
    have hnr := hC.proof_noret_gone htn
    obtain ⟨-, hspA, -, -, -, -⟩ := hC.jl.inv
    have hdB : (sys M sem (E.beside M sem fun _ => False)).Dead (D, τ₁, (τ₂, g₂, q)) :=
      dead_beside_iff.2 ((Sys3.dead_apart_iff (F := fun _ => False)).1
        ((merge_sim hW hM).dead (R := fun v u => JRel sem E u v) hJB hdead)).1
    obtain ⟨-, hspB, -, -, -, -⟩ := hJB.inv
    rcases hspA.left_or_left hspB hdj hae with h | h
    · refine hC.free.here (fun h0 => ?_) (hC.proof_dead hW hM hnr hdead)
      have : a ∈ σ₁.pool.dom := by
        rw [← hC.left.pool.dom_eq]
        exact FMap.mem_dom_of_eq_some h
      rw [h0] at this
      exact Finset.notMem_empty a this
    · exact hB.here (fun h0 => Finset.notMem_empty a (h0 ▸ FMap.mem_dom_of_eq_some h)) hdB

end Tr

end Inv

theorem NbC.proof_one (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : ValidRuns M sem Mid Sp D c p)
    (hn : NbR M sem Sp D c p) (hsup : Supports (↑D : Set 𝔸) (Tree.bind c d))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₀) (hK : Start E D₀ T t p o q)
    (hSp : StopOk sem Sp o) (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (hG : Sound M sem E (D₀, Cfg.one T t (Tree.bind c d) p o, q)) :
    ∃ (σ₂ : Cfg 𝔸 S W Fml Y) (g₁ : Part 𝔸 W Fml),
      NbC M sem E d Mid Sp t D D₀ (Cfg.one T t (Tree.bind c d) p o) q (Cfg.one T t c p o)
        (Cfg.one T t (Tree.bind c d) p o) σ₂ g₁ ∧ σ₂.pool.dom ∪ σ₂.out.dom = ∅ := by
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
  have hspL := (hrest (Tree.bind c d)).1
  rw [e] at hspL
  have hPL : PRel (Cont d) NoRes (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c d) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  have hK₁ : Known E D₀ (Cfg.one T t (Tree.bind c d) p o) q :=
    hK.known (hsup.mono (Finset.coe_subset.2 hD))
  have hσ₂ : Supports (↑D₀ : Set 𝔸)
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK₁.pool (Finset.mem_coe.2 hK.id)) (Finset.mem_coe.2 hK.id))
      Tbl.supports_nil
  have hSt : Start (E.resume M sem d fun _ => False) D₀ T t p o
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) :=
    hK.resume hW hM hE hI hsem hd (hsd.trans hD) (fun _ _ _ h => h) hσ₂ hside
  have hF₁ : Fits sem (Cfg.one T t c p o) g₁ := hPL.fits_iff.1 hfit₁
  have hA := hc.valid hW hD hSt hSp hF₁
  have hfr : (sys M sem (E.resume M sem d fun _ => False)).Always
      (Free M sem (E.resume M sem d fun _ => False))
      (D₀, Cfg.one T t c p o,
        ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) := by
    rintro ⟨D₂, τ, x⟩ hr₂ hne₂ hd₂
    exact nbR_iff.1 hn _ D₀ _ t T o hD hSt hSp hF₁ x ⟨D₂, τ, hr₂, hne₂, hd₂⟩
  have he : ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).pool.dom ∪
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).out.dom = ∅ := by
    ext a
    simp [Cfg.one, Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase]
  exact ⟨_, g₁, ⟨hD, hPL,
    JRel.mk hspL hside hF (Finset.Subset.refl _) (by rw [he]; exact Finset.empty_subset _),
    hA, hfr, hG, hK₁, hK.id, fun _ => by
      rw [hk]
      exact hSp⟩, he⟩

theorem NbR.proof_bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : ValidRuns M sem Mid Sp D c p) (hn : NbR M sem Sp D c p)
    (hk : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D' →
      NbR M sem Sp D' (d z) r)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c d) p) :
    NbR M sem Sp D (Tree.bind c d) p := by
  refine nbR_iff.2 fun E _ D₀ q t T o hD hK hSp hF q' => ?_
  rintro ⟨D', σ', hr, hne, hdead⟩
  obtain ⟨σ₂, g₁, hC, he⟩ := NbC.proof_one hW hM hE hI hsem hd hsd hc hn hv.sup hD hK hSp hF
    (hv.valid hW hD hK hSp hF).sound
  exact ((hC.proof_inv hW hM hE hI hsem hk he).proof_reach hW hM hE hI hsem hk hr).proof_not_dead hW hM hne hdead

theorem NbR.proof_node (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Mid : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R a × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (ha : ValidRuns M sem Mid Sp D (Tree.op a) p) (hn : NbR M sem Sp D (Tree.op a) p)
    (hk : ∀ D' r p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret r : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (r, p') ∈ Mid D' → NbR M sem Sp D' (κ r) p')
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.node a κ) p) :
    NbR M sem Sp D (Tree.node a κ) p := by
  have e : Tree.bind (Tree.op a) κ = Tree.node a κ := by
    rw [Tree.op, Tree.bind_node]
    simp only [Tree.ret_bind]
  have key := NbR.proof_bind hW hM hE hI hsem hκ hsd ha hn hk (by rw [e]; exact hv)
  rwa [e] at key

section ThrF

variable {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem AllThrF.proof_tr {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : AllThrF u.2.1)
    (ht : (sys M sem E).tr u u') : AllThrF u'.2.1 := by
  rcases ht with hs | ⟨acc, hm⟩
  · cases hs with
    | @mk D σ σ' q s B N z hF hst hd =>
      obtain ⟨⟨c, p⟩, hsc⟩ := FMap.mem_dom_iff.1 hst.mem_pool
      obtain ⟨c₀, rfl⟩ := h s c p hsc
      rcases Tree.cases c₀ with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
      · rw [Tree.thrF_bot] at hsc
        exact (hst.not_bot hsc).elim
      · rw [Tree.thrF_ret] at hsc
        obtain ⟨-, -, rfl⟩ := hst.ret_inv hsc
        intro s' c' p' hs'
        have hne : s' ≠ s := by
          rintro rfl
          simp [Cfg.dropThr, Cfg.putOut] at hs'
        exact h s' c' p' (by simpa [Cfg.dropThr, Cfg.putOut, hne] using hs')
      · rw [Tree.thrF_node_mk] at hsc
        obtain ⟨e, z', b, w', h', -, -, -, -, -, rfl⟩ := hst.base_inv hsc
        intro s' c' p' hs'
        by_cases hne : s' = s
        · subst hne
          have e' : (σ.setThr s' (Tree.thrF (κ b)) (h', p.2)).pool.val s' =
              some (Tree.thrF (κ b), (h', p.2)) := FMap.val_insert_self _ _ _
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hs'.symm.trans e'))
          exact ⟨κ b, rfl⟩
        · exact h s' c' p' (by
            have e' : (σ.setThr s (Tree.thrF (κ b)) (h', p.2)).pool.val s' = σ.pool.val s' :=
              FMap.val_insert_of_ne _ hne _
            rw [← e']
            exact hs')
  · cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      intro s c p hs
      have e : σ'.pool = σ.pool := hmv.ids.1
      exact h s c p (by rw [← e]; exact hs)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem AllThrF.proof_reach {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : AllThrF u.2.1)
    (hr : (sys M sem E).Reach u u') : AllThrF u'.2.1 := by
  induction hr with
  | refl => exact h
  | tail _ ht ih => exact ih.proof_tr ht

theorem NbR.proof_thrF (hW : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅)
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c₀ : Tree S.R X} {p : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post Sp D (Tree.thrF c₀) p) : NbR M sem Sp D (Tree.thrF c₀) p := by
  refine nbR_iff.2 fun E _ D₁ q t T o hD hK hSp hF q' => ?_
  rintro ⟨D', σ', hr, hne, hdead⟩
  have hall : AllThrF (Cfg.one T t (Tree.thrF c₀ : Tree (thrSigF 𝔸 Fml S).R X) p o) := by
    intro s c p' hs
    have hst : s = t := by
      by_contra hne'
      have : (Cfg.one T t (Tree.thrF c₀ : Tree (thrSigF 𝔸 Fml S).R X) p o).pool.val s = none :=
        FMap.val_single_of_ne hne' _
      rw [this] at hs
      cases hs
    subst hst
    have e : (Cfg.one T s (Tree.thrF c₀ : Tree (thrSigF 𝔸 Fml S).R X) p o).pool.val s =
        some (Tree.thrF c₀, p) := FMap.val_single_self _ _
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans e))
    exact ⟨c₀, rfl⟩
  have hall' : AllThrF σ' := AllThrF.proof_reach (u := (D₁, _, q)) (u' := (D', σ', q')) hall hr
  have hok := ((hv.valid hW hD hK hSp hF).reach hr).here.1
  obtain ⟨z, hz⟩ := hok.fits
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨⟨c, p'⟩, hac⟩ := FMap.mem_dom_iff.1 ha
  obtain ⟨c₁, rfl⟩ := hall' a c p' hac
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · rw [Tree.thrF_bot] at hac
    exact hdead.1 ⟨a, p', hac⟩
  · rw [Tree.thrF_ret] at hac
    exact hdead.2 _ (Or.inl (EStep.mk hz (Step.ret hac) (Finset.disjoint_empty_left _)))
  · rw [Tree.thrF_node_mk] at hac
    exact not_dead_act hz hok.nofault hac
      (fun O hO => Set.nonempty_iff_ne_empty.2 fun h0 => hnb ⟨k, v⟩ z.1 (h0 ▸ hO)) hdead

end ThrF

end Pool

end SSA

module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Faults.Thms

/-!
# Union of units in an open pool

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§§1.6, 3.3 and `notes/concurrent/refinement.md` §4.12 (O1), revision
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See `NOTICES/KrishnaswamiSSA`.

Independent proof of the union rule. The single-transition projection
adapts Krishnaswami's `split_sim` and `BStep.ids` in `SC/Thread/PoolBeside.lean`.
A fresh child belongs to the side of the thread that took the step.
-/

public section

universe u

namespace SSA.Refinement.NoFault.BridgeProofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : A → Finset A → Set (X × Part A W F)}
  {E : Pool.Env A W F X} {q : E.Q} {D : Finset A} {σ σ₁ σ₂ : Cfg A S W F X}
  {g₁ g₂ : Part A W F} {u u' : Finset A × Cfg A S W F X × E.Q}
  {v : Finset A × Cfg A S W F X × (Cfg A S W F X × Part A W F × E.Q)}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem swap (h : Split σ σ₁ σ₂) :
    Split σ (σ₂.withTbl σ.toTbl) (σ₁.withTbl Tbl.nil) := by
  exact ⟨rfl, rfl, h.pool.symm, h.tok.symm, h.tokR, h.tokL, h.out.symm, join_comm h.rest⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem split_fault (h : Split σ σ₁ σ₂) :
    LFault M sem D σ ↔ LFault M sem D σ₁ ∨ LFault M sem D σ₂ := by
  constructor
  · rintro ⟨t, c, p, ht, bad⟩
    rcases h.pool.cases ht with ⟨l, _⟩ | ⟨r, _⟩
    · exact .inl ⟨t, c, p, l, (h.tok_left (FMap.mem_dom_of_eq_some l)).symm ▸ bad⟩
    · exact .inr ⟨t, c, p, r, (h.tok_right (FMap.mem_dom_of_eq_some r)).symm ▸ bad⟩
  · rintro (⟨t, c, p, ht, bad⟩ | ⟨t, c, p, ht, bad⟩)
    · exact ⟨t, c, p, h.pool.left ht, h.tok_left (FMap.mem_dom_of_eq_some ht) ▸ bad⟩
    · exact ⟨t, c, p, h.pool.right ht, h.tok_right (FMap.mem_dom_of_eq_some ht) ▸ bad⟩

omit [Nominal A X] in
theorem beside (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (hq : ∀ i, Monotone (Q i)) (f : E.Q → Prop) (hj : JRel sem E u v)
    (h : FreeQ M sem Q E u) : FreeQ M sem Q (E.beside M sem f) v := by
  intro w run
  obtain ⟨w', run', j⟩ := beside_merge hw hm f hj run
  obtain ⟨nf, post⟩ := h _ run'
  cases j with
  | mk sp _ _ sub _ =>
    exact ⟨fun hf => nf ((split_fault sp).mpr (.inl (hf.mono sub))),
      fun i x r hi => hq i sub (post i x r (sp.out.left hi))⟩

private abbrev ids (σ : Cfg A S W F X) := σ.pool.dom ∪ σ.out.dom

omit [Nominal A X] in
private theorem fresh_ids {s : A} {B N : Finset A} {l : MvLbl A W F X}
    (h : BStep M sem σ₁ s B N l σ₂) : ids σ₂ ⊆ ids σ₁ ∪ B := by
  cases h with
  | fork ht pr pc j fresh out act => exact (BStep.fork (M := M) ht pr pc j fresh out act).ids
  | base ht _ _ _ _ _ _ | node ht _ _ =>
    simp only [ids, Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)]
    exact Finset.subset_union_left
  | stop _ _ _ | stopRest _ _ _ _ =>
    exact (Finset.union_subset_union (Finset.erase_subset _ _) (Finset.Subset.refl _)).trans
      Finset.subset_union_left
  | ret ht => exact (BStep.ret (M := M) (sem := sem) ht).ids

variable [MulAction (FinPerm A) E.Q]

/-- Use the *same* active id for every projection. A sibling can only gain
a fresh id when it contains that active thread. -/
private theorem project (hw : NomSepAlg.W1 A W) (hk : Known E u.1 u.2.1 u.2.2)
    (hf : ¬ LFault M sem u.1 u.2.1) (tr : (sys M sem E).tr u u') :
    ∃ s : A, ∀ v, JRel sem E u v → u.1 = v.1 →
      ∃ v', (W3 M sem E).joined.tr v v' ∧ JRel sem E u' v' ∧ u'.1 = v'.1 ∧
        ∀ i ∈ ids v'.2.2.1, i ∈ ids v.2.2.1 ∨ (i ∉ u.1 ∧ s ∈ ids v.2.2.1) := by
  rcases tr with st | ⟨acc, mv⟩
  · cases st with
    | @mk D σ σ' q s B N z hF hs hd =>
      refine ⟨s, ?_⟩
      intro v j eq
      cases j with
      | @mk _ D₁ _ σ₁ σ₂ g₁ _ sp side _ _ hi =>
        obtain rfl : D = D₁ := eq
        have hF₁ := sp.fitsAt_left side hF
        have fit' : Fits sem σ' (E.part q) := hs.fits ⟨z, hF⟩
        obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp hs.mem_pool
        rcases sp.pool.cases ht with ⟨l, _⟩ | ⟨r, _⟩
        · obtain ⟨σ₁', step, sp'⟩ := hs.split_left sp side hF l
          refine ⟨(_, σ₁', (σ₂, g₁, q)), .inl (.inl (EStep.mk hF₁ step hd)),
            .mk sp' side fit' (Finset.Subset.refl _) ?_, rfl, fun _ h => .inl h⟩
          exact hi.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        · have nf : ¬ LocalOutcomes.ThreadFault M sem D (σ.tok.val s) c p :=
            fun bad => hf (LocalOutcomes.lfault_iff.mpr ⟨s, c, p, ht, bad⟩)
          obtain ⟨σ₂', g₁', _, σ₁', b, side', move, sp'⟩ :=
            split_right hw hs sp side hF (Cfg.supports_thr hk.pool ht).2.1 nf
              (hd.mono_right Finset.subset_union_left) r
          obtain ⟨z', hF'⟩ := fit'
          refine ⟨(_, σ₁', (σ₂', g₁', q)), .inl (.inr (EMove.mk hF₁ (BsThr.mk b side')
            move ⟨z', sp'.fitsAt_left side' hF'⟩ hd)),
            .mk sp' side' ⟨z', hF'⟩ (Finset.Subset.refl _) ?_, rfl, ?_⟩
          · exact (b.ids.trans (Finset.union_subset_union hi (Finset.Subset.refl _))).trans
              Finset.subset_union_left
          · intro i hi'
            rcases Finset.mem_union.mp (fresh_ids b hi') with old | new
            · exact .inl old
            · exact .inr ⟨Finset.disjoint_left.mp (hd.mono_right Finset.subset_union_left) new,
                Finset.mem_union_left _ (FMap.mem_dom_of_eq_some r)⟩
  · cases mv with
    | @mk D σ σ' q q' B N l z hF hmE hmv fit' hd =>
      refine ⟨Classical.arbitrary A, ?_⟩
      intro v j eq
      cases j with
      | @mk _ D₁ _ σ₁ σ₂ g₁ _ sp side _ _ hi =>
        obtain rfl : D = D₁ := eq
        have hF₁ := sp.fitsAt_left side hF
        have hi' : ids σ₂ ⊆ D ∪ N ∪ supp z.1 :=
          hi.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        rcases hmv.split_env fit' sp side with
          ⟨σ₁', g₁', sp', side', mv₁, new⟩ | ⟨s, x, r, r', rfl, ho, hr, hj, sp', side'⟩
        · obtain ⟨z', hF'⟩ := fit'
          exact ⟨(_, σ₁', (σ₂, g₁', q')), .inr ⟨acc, EMove.mk hF₁
            (BsEnv.env hmE new hmv.ok side') mv₁ ⟨z', sp'.fitsAt_left side' hF'⟩ hd⟩,
            .mk sp' side' ⟨z', hF'⟩ (Finset.Subset.refl _) hi', rfl, fun _ h => .inl h⟩
        · have sub : ids ((σ₂.dropOut s).dropTok s) ⊆ ids σ₂ :=
            Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)
          exact ⟨(_, σ₁, ((σ₂.dropOut s).dropTok s, g₁, q')),
            .inr ⟨acc, EMove.mk hF₁ (BsEnv.take hmE ho hr hj side') (Move.quiet rfl) ⟨z, hF₁⟩ hd⟩,
            .mk sp' side' fit' (Finset.Subset.refl _) (sub.trans hi'), rfl, fun _ h => .inl (sub h)⟩

theorem split_transition (hw : NomSepAlg.W1 A W) (hk : Known E u.1 u.2.1 u.2.2)
    (hf : ¬ LFault M sem u.1 u.2.1) (hj : JRel sem E u v) (eq : u.1 = v.1)
    (tr : (sys M sem E).tr u u') :
    ∃ v', (W3 M sem E).joined.tr v v' ∧ JRel sem E u' v' ∧ u'.1 = v'.1 := by
  obtain ⟨_, go⟩ := project hw hk hf tr
  obtain ⟨v', step, j, hd, _⟩ := go v hj eq
  exact ⟨v', step, j, hd⟩

/-- Each id has some valid split view in which it is outside the sibling. -/
private def Covered (M : Machine A S W) (sem : F → Set (Part A W F))
    (Q : A → Finset A → Set (X × Part A W F)) (E : Pool.Env A W F X) (f : E.Q → Prop)
    (u : Finset A × Cfg A S W F X × E.Q) : Prop :=
  ∀ i : A, ∃ v, JRel sem E u v ∧ u.1 = v.1 ∧
    i ∉ ids v.2.2.1 ∧ FreeQ M sem Q (E.beside M sem f) v

variable {f : E.Q → Prop}

omit [MulAction (FinPerm A) E.Q] [Nominal A X] in
private theorem Covered.now (hc : Covered M sem Q E f u) :
    ¬ LFault M sem u.1 u.2.1 ∧ ∀ i x r, u.2.1.out.val i = some (x, r) → (x, r) ∈ Q i u.1 := by
  constructor
  · rintro ⟨t, c, p, ht, bad⟩
    obtain ⟨v, j, hd, notIn, h⟩ := hc t
    rw [hd] at bad
    cases j with
    | mk sp _ _ _ _ =>
      rcases sp.pool.cases ht with ⟨l, _⟩ | ⟨r, _⟩
      · exact (h _ (.refl _)).1 ⟨t, c, p, l, (sp.tok_left (FMap.mem_dom_of_eq_some l)).symm ▸ bad⟩
      · exact notIn (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some r))
  · intro i x r hi
    obtain ⟨v, j, hd, notIn, h⟩ := hc i
    rw [hd]
    cases j with
    | mk sp _ _ _ _ =>
      rcases sp.out.cases hi with ⟨l, _⟩ | ⟨r', _⟩
      · exact (h _ (.refl _)).2 i x r l
      · exact (notIn (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some r'))).elim

private theorem Covered.next (hw : NomSepAlg.W1 A W) (hk : Known E u.1 u.2.1 u.2.2)
    (hc : Covered M sem Q E f u) (tr : (sys M sem E).tr u u') : Covered M sem Q E f u' := by
  obtain ⟨s, go⟩ := project hw hk hc.now.1 tr
  intro i
  -- Follow the active thread for a fresh id, and the old owner for a known one.
  obtain ⟨v, j, eq, own, h⟩ := hc (if i ∈ u.1 then i else s)
  obtain ⟨v', st, j', eq', growth⟩ := go v j eq
  refine ⟨v', j', eq', ?_, h.reach (reach_beside_iff.mpr (.single st))⟩
  intro hi
  rcases growth i hi with old | ⟨fresh, active⟩
  · have hd : i ∈ u.1 := by
      rw [eq]
      cases j with | mk _ _ _ _ incl => exact incl old
    rw [ite_eq_left hd] at own
    exact own old
  · rw [ite_eq_right fresh] at own
    exact own active

theorem of_cover (hw : NomSepAlg.W1 A W) (hk : Known E u.1 u.2.1 u.2.2)
    (hc : ∀ i : A, ∃ v, JRel sem E u v ∧ u.1 = v.1 ∧
      i ∉ v.2.2.1.pool.dom ∪ v.2.2.1.out.dom ∧ FreeQ M sem Q (E.beside M sem f) v) :
    FreeQ M sem Q E u := by
  intro w run
  apply Covered.now (f := f)
  induction run with
  | refl => exact hc
  | tail hr tr ih => exact Covered.next hw (Known.reach hw hr hk) ih tr

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem disjoint_ids (sp : Split σ σ₁ σ₂) (h : Disjoint σ.pool.dom σ.out.dom) :
    Disjoint (ids σ₁) (ids σ₂) := by
  apply Finset.disjoint_left.mpr
  intro i l r
  rcases Finset.mem_union.mp l with l | l <;> rcases Finset.mem_union.mp r with r | r
  · exact Finset.disjoint_left.mp sp.pool.disjoint l r
  · exact Finset.disjoint_left.mp h (sp.pool_sub_left l) (sp.out_sub_right r)
  · exact Finset.disjoint_left.mp h (sp.pool_sub_right r) (sp.out_sub_left l)
  · exact Finset.disjoint_left.mp sp.out.disjoint l r

theorem union (hw : NomSepAlg.W1 A W) (hk : Known E D σ q) (hf : Fits sem σ (E.part q))
    (sp : Split σ σ₁ σ₂) (l : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (r : BigJoin ((σ₁.withTbl Tbl.nil).part (E.part q)) (σ₁.withTbl Tbl.nil).slots g₂)
    (hl : FreeQ M sem Q (E.beside M sem f) (D, σ₁, (σ₂, g₁, q)))
    (hr : FreeQ M sem Q (E.beside M sem f) (D, σ₂.withTbl σ.toTbl, (σ₁.withTbl Tbl.nil, g₂, q))) :
    FreeQ M sem Q E (D, σ, q) := by
  apply of_cover (f := f) hw hk
  intro i
  have known := Cfg.ids_subset hk.pool
  by_cases h : i ∈ ids σ₂
  · have no : i ∉ ids σ₁ := Finset.disjoint_right.mp (disjoint_ids sp hf.choose_spec.out) h
    have sub := (Finset.union_subset_union sp.pool_sub_left sp.out_sub_left).trans known
    exact ⟨_, .mk (swap sp) r hf (Finset.Subset.refl _) sub, rfl, no, hr⟩
  · have sub := (Finset.union_subset_union sp.pool_sub_right sp.out_sub_right).trans known
    exact ⟨_, .mk sp l hf (Finset.Subset.refl _) sub, rfl, h, hl⟩

end SSA.Refinement.NoFault.BridgeProofs

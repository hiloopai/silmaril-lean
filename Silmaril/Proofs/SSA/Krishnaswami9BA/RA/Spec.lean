module

public import Silmaril.SSA.Krishnaswami9BA.RA.Spec.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Spec.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)

variable {R} {k : S.Kind} {a : S.Arg k} {n : Finset 𝔸} {Pre : Set W} {Post : S.Ret k → Set W}
  {fr : Prop}

theorem proof_spec_step (hn : supp (𝔸 := 𝔸) a ⊆ n)
    (hPost : ∀ π : FinPerm 𝔸, (∀ c ∈ n, π c = c) → ∀ x h, h ∈ Post x → π • h ∈ Post (π • x))
    (hsp : M.SpecAt k a n Pre Post fr) {V : RA.View 𝔸} {p : Mem} (hc : R.Cur V p)
    (hpre : R.erase p ∈ Pre) {g m : Mem} (hj : Join p g m) :
    R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m ≠ none ∧
      ∀ (B : Finset 𝔸) (x : S.Ret k) (V' : RA.View 𝔸) (m' : Mem),
        R.MR.ActStep (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m B (x, V') m' → Disjoint B n →
          ∃ p', Join p' g m' ∧ V ≤ V' ∧ R.Cur V' p' ∧ R.erase p' ∈ Post x ∧
            supp (𝔸 := 𝔸) (((x, V'), p') : (S.Ret k × RA.View 𝔸) × Mem) ⊆
              n ∪ supp V ∪ supp p ∪ B ∧ (fr → supp x ⊆ B) := by
  have h0 : M.step ⟨k, a⟩ (R.erase p) ≠ none := by
    obtain ⟨O, hO, -⟩ := hsp _ hpre emp _ (join_emp _)
    rw [hO]
    exact Option.some_ne_none O
  refine ⟨R.act_safe k a hc hj h0, fun B x V' m' hs hBn => ?_⟩
  obtain ⟨⟨O, hstep, hmem, -, hdw⟩, hVV⟩ := R.act_erase k a V m B x V' m' hs
  obtain ⟨p', hj', hc', hsV, hsp'⟩ := R.act_cur k a hc hj h0 B x V' m' hs
  obtain ⟨O₁, hstep₁, -, hO⟩ := hsp _ hpre _ _ (R.erase_join hj)
  obtain rfl : O₁ = O := Option.some.inj (hstep₁.symm.trans hstep)
  obtain ⟨B₀, x₀, h₀, w₀, heq, hB₀, hj₀, hpost₀, hs₀, hfr₀⟩ := hO _ hmem
  have hw := R.sc_w1 _ _ _ (R.erase_join hj)
  have hB : Disjoint B (n ∪ supp (R.erase p) ∪ supp (R.erase g)) := by
    rw [Finset.union_assoc, ← hw]
    exact Finset.disjoint_union_right.2 ⟨hBn, hdw⟩
  obtain ⟨π, hπ, hfix, -, hiff⟩ := Res.exists_perm_of_mk_eq heq.symm _ hB₀ hB
  have e1 : π • x₀ = x := congrArg Prod.fst hπ
  have e2 : π • w₀ = R.erase m' := congrArg Prod.snd hπ
  have hg : π • R.erase g = R.erase g :=
    smul_eq_of_fixes_supp fun c hc => hfix c (Finset.mem_union_right _ hc)
  have hjπ : Join (π • h₀) (R.erase g) (R.erase m') := by
    have := NomSepAlg.join_smul π hj₀
    rwa [hg, e2] at this
  have eh : π • h₀ = R.erase p' := join_cancel hjπ (R.erase_join hj')
  have hpost : R.erase p' ∈ Post x := by
    have := hPost π (fun c hc => hfix c
      (Finset.mem_union_left _ (Finset.mem_union_left _ hc))) x₀ h₀ hpost₀
    rwa [e1, eh] at this
  -- the names of the result
  obtain ⟨h', hjh, hs'⟩ := Machine.nb_rep R.sc_w1 (D₀ := n) heq hB hB₀ hj₀ hs₀
  have hsx : supp (𝔸 := 𝔸) x ⊆ n ∪ supp p ∪ B := fun c hc => by
    have h1 := hs' (by rw [supp_prod]; exact Finset.mem_union_left _ hc)
    simp only [Finset.mem_union] at h1 ⊢
    rcases h1 with (h1 | h1) | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (R.supp_erase p h1))
    · exact Or.inr h1
  refine ⟨p', hj', hVV, hc', hpost, fun c hc => ?_, fun hf c hc => ?_⟩
  · rw [supp_prod, supp_prod] at hc
    simp only [Finset.mem_union] at hc ⊢
    rcases hc with (hc | hc) | hc
    · have := hsx hc
      simp only [Finset.mem_union] at this
      tauto
    · have h1 := hsV hc
      simp only [Finset.mem_union] at h1
      rcases h1 with (h1 | h1) | h1
      · exact Or.inl (Or.inl (Or.inl (hn h1)))
      · exact Or.inl (Or.inl (Or.inr h1))
      · have := hsx h1
        simp only [Finset.mem_union] at this
        tauto
    · have h1 := hsp' hc
      simp only [Finset.mem_union] at h1
      rcases h1 with ((h1 | h1) | h1) | h1
      · exact Or.inl (Or.inl (Or.inl (hn h1)))
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inr h1)
      · have := hsx h1
        simp only [Finset.mem_union] at this
        tauto
  · have hc' : π⁻¹ c ∈ supp (𝔸 := 𝔸) x₀ := by
      rw [← mem_supp_smul, e1]
      exact hc
    have h1 := (hiff _ (by rw [supp_prod]; exact Finset.mem_union_left _ hc')).1 (hfr₀ hf hc')
    rwa [FinPerm.apply_inv_self] at h1

theorem proof_spec_ra (hn : supp (𝔸 := 𝔸) a ⊆ n)
    (hPost : ∀ π : FinPerm 𝔸, (∀ c ∈ n, π c = c) → ∀ x h, h ∈ Post x → π • h ∈ Post (π • x))
    (hsp : M.SpecAt k a n Pre Post fr) : R.RSpecAt k a n Pre Post fr := by
  intro V p hc hpre g m hj
  obtain ⟨hne, hall⟩ := proof_spec_step hn hPost hsp hc hpre hj
  obtain ⟨O', hO'⟩ := Option.ne_none_iff_exists'.1 hne
  refine ⟨O', hO', fun hem => ?_, fun o ho => ?_⟩
  · obtain ⟨O, hO, hOne, -⟩ := hsp _ hpre _ _ (R.erase_join hj)
    obtain rfl := Option.some.inj (hO.symm.trans (R.step_erase k a V m hO'))
    exact hOne (by rw [hem]; exact Set.image_empty _)
  · obtain ⟨B, ⟨⟨x, V'⟩, m'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (n ∪ supp V ∪ supp m)
    have e := Res.mk_inter_supp (𝔸 := 𝔸) B (((x, V'), m') : (S.Ret k × RA.View 𝔸) × Mem)
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right] at hd
    have hi : ∀ {s : Finset 𝔸}, Disjoint B s →
        Disjoint (B ∩ supp (𝔸 := 𝔸) (((x, V'), m') : (S.Ret k × RA.View 𝔸) × Mem)) s :=
      fun h => Finset.disjoint_of_subset_left Finset.inter_subset_left h
    obtain ⟨p', hj', hVV, hc', hpost, hsupp, hfr⟩ := hall _ x V' m'
      ⟨O', hO', (congrArg (fun o => o ∈ O') e).mpr ho, Finset.inter_subset_right, hi hd.2⟩
      (hi hd.1.1)
    refine ⟨_, x, V', p', m', e.symm, ?_, hj', hVV, hc', hpost, hsupp, hfr⟩
    rw [Finset.union_assoc, ← R.w1 _ _ _ hj, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hi hd.1.1, hi hd.1.2⟩, hi hd.2⟩

end Over

end RAV

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Views

variable {V V' : RA.View 𝔸} {p g m m' : Mem 𝔸} {l : 𝔸} {B : Finset 𝔸}

theorem proof_spec_read_view (hc : Cur V p) (hj : Join p g m) (hl : l ∈ p.dom) {x : Val 𝔸}
    (hs : (mach 𝔸).ActStep ⟨SEOpD16.read, (l, V)⟩ m B (x, V') m') : V' = V ∧ m' = m := by
  obtain ⟨h, e⟩ := exists_hist hl
  obtain ⟨O, hstep, hmem, hsub, -⟩ := hs
  obtain ⟨-, -, -, rfl, rfl⟩ := read_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
  exact ⟨RA.View.sup_eq_left (hc l h e).1, rfl⟩

theorem proof_spec_write_view (hj : Join p g m) (hl : l ∈ p.dom) {w : Val 𝔸} {x : PUnit}
    (hs : (mach 𝔸).ActStep ⟨SEOpD16.write, ((l, w), V)⟩ m B (x, V') m') :
    ∃ t, V.ts l < t ∧ V' = V.set l t := by
  obtain ⟨h, e⟩ := exists_hist hl
  obtain ⟨O, hstep, hmem, hsub, -⟩ := hs
  obtain ⟨-, -, t, -, h1, -, rfl, -⟩ := write_mem (FMap.excl_join_val_left hj e) hstep hmem hsub
  exact ⟨t, h1, rfl⟩

end Views

namespace Over

variable {S₀ : ActSig.{0}} {Srt : Type} {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)]
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M₀ Mem)

open Machine in
theorem proof_machT_observe_step {s : Srt} {𝓟 : Fam 𝔸 (El s) W} {e : El s} (V : RA.View 𝔸)
    {p g m : Mem} (hd : 𝓟.Functional) (hp : R.erase p ∈ 𝓟.sat e) (hj : Join p g m) :
    (R.machT El).step (⟨.inr (.observe s), (𝓟, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m =
      some {Res.mk ∅ ((e, V), m)} := by
  have hT : TStepD16 𝔸 S₀ El W ⟨.inr (.observe s), 𝓟⟩ := hd
  have hsc : (M₀.withGhostTD16 El).step (⟨.inr (.observe s), 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act)
      (R.erase m) = some {Res.mk ∅ (e, R.erase m)} := by
    refine (only_step_of (M := M₀.withGhost El) hT (R.erase m)).trans ?_
    show orFault (observeSet (A := El s) 𝓟 (R.erase m)) = _
    rw [observeSet_eq hd (join_comm (R.erase_join hj)) hp R.sc_w1, orFault_singleton]
    rfl
  refine (R.machT_step_inr (.observe s) 𝓟 V m).trans ?_
  rw [hsc, Option.map_some]
  refine congrArg some (Set.ext fun o => ?_)
  refine (R.mem_ghostOut_iff (γ := .observe s) (𝓟 := 𝓟) V hsc).trans ?_
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨e', -⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.1 hb)
    obtain ⟨rfl, -⟩ := Prod.mk.inj e'
    rfl
  · rintro rfl
    exact ⟨e, rfl, rfl⟩

end Over

end RAV

end SSA

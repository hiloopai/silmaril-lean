module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidFrame.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem ThrFault.proof_unframe {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    {o : Option Fml} (hj : Join p f pf)
    (hns : ∀ κ, c ≠ Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ)
    (h : ThrFault M sem D c pf o) : ThrFault M sem D c p o := by
  cases h with
  | act hc hjw hstep =>
    obtain ⟨g', -, hjw'⟩ := join_assoc hj.1 hjw
    exact .act hc hjw' hstep
  | frame hc hjw hstep hd hno =>
    obtain ⟨g', hg', hjw'⟩ := join_assoc hj.1 hjw
    refine .frame hc hjw' hstep hd fun h' hh => ?_
    obtain ⟨bc, -, h2⟩ := join_assoc (join_comm hg') (join_comm hh)
    exact hno bc (join_comm h2)
  | fork hc hn =>
    refine .fork hc fun ⟨hP, pc, pp, hpc, hsp⟩ => hn ⟨hP, ?_⟩
    obtain ⟨bc, -, h2⟩ := join_assoc hsp hj
    exact ⟨pc, bc, hpc, h2⟩
  | stop hc _ => exact (hns _ hc).elim
  | join hc hn =>
    refine .join hc fun ⟨Q, p₀, h0⟩ => hn ?_
    obtain ⟨af, -, h2⟩ := join_xchg h0 hj
    exact ⟨Q, af, h2⟩
  | detach hc hn =>
    refine .detach hc fun ⟨Q, p₀, h0, hQ⟩ => hn ?_
    obtain ⟨af, -, h2⟩ := join_xchg h0 hj
    exact ⟨Q, af, h2, hQ⟩
  | newlock hc hn =>
    refine .newlock hc fun ⟨hR, pR, p₀, hpR, hsp⟩ => hn ⟨hR, ?_⟩
    obtain ⟨bc, -, h2⟩ := join_assoc hsp hj
    exact ⟨pR, bc, hpR, h2⟩
  | acquire hc hn =>
    refine .acquire hc fun ⟨cl, p₀, hcl, h0⟩ => hn ?_
    obtain ⟨af, -, h2⟩ := join_xchg h0 hj
    exact ⟨cl, af, hcl, h2⟩
  | release hc hn =>
    refine .release hc fun ⟨cl, p₀, pR, p₁, hcl, h0, hpR, h1⟩ => hn ?_
    obtain ⟨af, h2, h3⟩ := join_xchg h0 hj
    obtain ⟨bc, -, h4⟩ := join_assoc h1 h2
    exact ⟨cl, af, pR, bc, hcl, h3, hpR, h4⟩
  | destroy hc hn =>
    refine .destroy hc fun ⟨R, p₀, h0⟩ => hn ?_
    obtain ⟨af, -, h2⟩ := join_xchg h0 hj
    exact ⟨R, af, h2⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_out_val_other {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s t : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ') (hts : t ≠ s) :
    σ'.out.val t = σ.out.val t := by
  cases h <;>
    simp_all [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setRest, Cfg.setTok,
      Cfg.dropTok]

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem FrGone.proof_tr {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : FrGone E t v) (ht : (sys M sem (E.framed sem t f)).tr v v') : FrGone E t v' := by
  rcases ht with hs | ⟨acc, hm⟩
  · have hs' : EStep M sem (E.framed sem t f).part v v' := hs
    cases hs' with
    | @mk D σ σ' x s B N z hF hst hd =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h.1), fun hx => ?_⟩
      obtain ⟨hp, ho⟩ := h.2 hx
      have hts : t ≠ s := fun e => hp (e ▸ hst.mem_pool)
      have htB : t ∉ B := fun hb =>
        Finset.disjoint_left.1 (hd.mono_right Finset.subset_union_left) hb h.1
      exact ⟨FMap.not_mem_dom_iff.2
          ((hst.pool_val_other hts htB).trans (FMap.not_mem_dom_iff.1 hp)),
        FMap.not_mem_dom_iff.2 ((hst.proof_out_val_other hts).trans (FMap.not_mem_dom_iff.1 ho))⟩
  · have hm' : EMove sem (E.framed sem t f).part
        (fun q B N l q' => (E.framed sem t f).move q B N l acc q') v v' := hm
    cases hm' with
    | @mk D σ σ' x x' B N l z hF hmE hmv hfit hd =>
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h.1), fun hx => ?_⟩
      have hp : σ'.pool = σ.pool := by cases hmv <;> rfl
      have hmE' : FrMove sem E t f x B N l acc x' := hmE
      cases hmE' with
      | keep _ _ _ _ => cases hx
      | give hmE₀ hj =>
        obtain ⟨ho, -, -, rfl⟩ := hmv.cont_inv
        refine ⟨fun hin => Finset.disjoint_left.1 hF.out hin (FMap.mem_dom_of_eq_some ho), ?_⟩
        exact FMap.not_mem_dom_iff.2 (FMap.val_erase_self _ _)
      | free hmE₀ =>
        obtain ⟨hp₀, ho₀⟩ := h.2 rfl
        refine ⟨hp ▸ hp₀, fun hin => ho₀ ?_⟩
        obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hin
        exact FMap.mem_dom_of_eq_some (hmv.out_sub he)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem FrGone.proof_reach {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : FrGone E t v) (hr : (sys M sem (E.framed sem t f)).Reach v v') : FrGone E t v' := by
  induction hr with
  | refl => exact h
  | tail _ ht ih => exact ih.proof_tr ht

theorem FrRelOf.proof_okAt {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {I : Finset 𝔸 → Cfg 𝔸 S W Fml X → E.Q × Option (Part 𝔸 W Fml) →
      Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (hR : FrRelOf E t f I u v) (hok : Ok M sem (E.framed sem t f) v)
    (hat : OkAt M sem Post (fun _ => ∅) t v.1 v.2.1) (hg : FrGone E t v) :
    OkAt M sem (Machine.framePostD Post f) (fun _ => ∅) t u.1 u.2.1 := by
  cases hR with
  | @thr D σ q c p pf gf ht hpf hgf hI =>
    have hns : ∀ κ, c ≠ Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ :=
      fun κ e => hat.stop κ p (e ▸ ht)
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, c', p', hs, hf⟩
      by_cases hst : s = t
      · subst hst
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj
          (Option.some.inj ((FMap.val_insert_self _ _ _).symm.trans hs))
        exact hat.nofault ⟨s, _, p, ht, ThrFault.proof_unframe hpf hns hf⟩
      · exact hat.nofault ⟨s, c', p', (FMap.val_insert_of_ne _ hst _).symm.trans hs, hf⟩
    · intro s x r ho
      obtain ⟨rfl, -⟩ := hat.out s x r ho
      obtain ⟨z, hFz⟩ := hok.fits
      exact (Finset.disjoint_left.1 hFz.out (FMap.mem_dom_of_eq_some ht)
        (FMap.mem_dom_of_eq_some ho)).elim
    · intro κ r hs
      obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj ((FMap.val_insert_self _ _ _).symm.trans hs))
      exact (hns κ e).elim
  | @out D σ q x p pf gf ht hpf hgf =>
    refine ⟨fun hf => hat.nofault hf, ?_, fun κ r hs => hat.stop κ r hs⟩
    intro s y r ho
    by_cases hst : s = t
    · subst hst
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (Option.some.inj ((FMap.val_insert_self _ _ _).symm.trans ho))
      exact ⟨rfl, p, hpf, (hat.out s _ p ht).2⟩
    · exact absurd (hat.out s y r ((FMap.val_insert_of_ne _ hst _).symm.trans ho)).1 hst
  | done =>
    refine ⟨hat.nofault, ?_, hat.stop⟩
    intro s x r ho
    obtain ⟨rfl, -⟩ := hat.out s x r ho
    exact ((hg.2 rfl).2 (FMap.mem_dom_of_eq_some ho)).elim

theorem ValidRuns.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) (hpf : Join p f pf) :
    ValidRuns M sem (Machine.framePostD Post f) (fun _ => ∅) D c pf := by
  have hW' := part_W1 (Fml := Fml) hW
  refine ⟨hv.sup, fun E _ D₁ q t T o hD hK hSp hF D' σ' q' hr => ?_⟩
  obtain ⟨z, hFz⟩ := hF
  -- the start beside `E` with `f`
  obtain ⟨gf, hgf⟩ := hFz.join_of_thr (FMap.val_single_self _ _) hpf
  have hp : supp p ⊆ D₁ := fun a ha => hK.part (by
    rw [hW' _ _ _ hpf]
    exact Finset.mem_union_left _ ha)
  have hf : supp f ⊆ D₁ := fun a ha => hK.part (by
    rw [hW' _ _ _ hpf]
    exact Finset.mem_union_right _ ha)
  have hgf' : supp gf ⊆ D₁ := by
    rw [hW' _ _ _ hgf]
    exact Finset.union_subset (hK.env.supp_part (Finset.Subset.refl _) hK.state) hf
  have hK' : Start (E.framed sem t f) D₁ T t p o (q, some gf) :=
    ⟨hK.env.framed hW hsem hK.id hf, hK.id, hK.tbl, hp, hK.tok,
      supports_pair hK.state fun π hπ => congrArg some (supports_iff_supp.2 hgf' π hπ)⟩
  have hF' : Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf)) := by
    refine ⟨z, ?_⟩
    rw [← Cfg.one_setThr T t c p pf o] at hFz
    exact (fitsAt_thr_iff (FMap.val_single_self _ _) hpf hgf).1 hFz
  -- the pool without the frame is valid there
  have hval := hv.valid hW hD hK' hSp hF'
  have hfs : FrSound M sem E t f D₁ (Cfg.one T t c p o) (q, some gf) := fun v' hr' =>
    ⟨(hval v' hr').1, fun κ r ht => (hval v' hr').2.stop κ r ht⟩
  -- the run with the frame is a run without
  obtain ⟨v', hr', hR⟩ := (frame_sim_of frInv_sound).reach
    (FrRelOf.one (I := fun D σ x _ _ => FrSound M sem E t f D σ x) hfs hpf hgf) hr
  have hg : FrGone E t v' :=
    FrGone.proof_reach (v := (D₁, Cfg.one T t c p o, (q, some gf))) ⟨hK.id, fun e => by cases e⟩ hr'
  exact hR.proof_okAt (hval v' hr').1 (hval v' hr').2 hg

end Pool

end SSA

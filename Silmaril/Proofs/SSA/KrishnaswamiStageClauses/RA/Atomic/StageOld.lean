module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOld.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOld.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

open _root_.SSA.Std (SEOpD16)

section Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}

theorem proof_mem_ptsTo_iff {l : 𝔸} {v : Val 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml} :
    p ∈ ptsTo Fam Fml l v V ↔ p ∈ stdA Fam Fml {Heap.single l v} V := by
  constructor
  · rintro ⟨h, hv, hVw, hTs, rfl⟩
    exact ⟨FMap.single l ⟨h⟩, rfl, erase_eq_single.2 ⟨h, rfl, hv⟩, cur_single.2 ⟨hVw, hTs⟩⟩
  · rintro ⟨m, rfl, he, hc⟩
    obtain ⟨h, rfl, hv⟩ := erase_eq_single.1 he
    exact ⟨h, hv, (cur_single.1 hc).1, (cur_single.1 hc).2, rfl⟩

theorem proof_emp_mem_stdA (V : RA.View 𝔸) : (emp : APart 𝔸 Fam Fml) ∈ stdA Fam Fml {emp} V :=
  ⟨emp, rfl, erase_emp, cur_emp V⟩

theorem proof_eq_emp_of_mem_stdA {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}
    (h : p ∈ stdA Fam Fml {emp} V) : p = emp := by
  obtain ⟨m, rfl, he, -⟩ := h
  obtain rfl : m = emp := (over 𝔸).toErasure.eq_emp_of_erase he
  rfl

theorem proof_aSafe_std (k : SEOpD16) {a : _root_.SSA.Ref.TyDen (_root_.SSA.Std.base 𝔸) (_root_.SSA.Std.sigD16.esrc k)}
    {g : _root_.SSA.Ref.TyDen (_root_.SSA.Std.base 𝔸) ((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).G} {D : Finset 𝔸} {V : RA.View 𝔸}
    {p : APart 𝔸 Fam Fml} (ha : supp (𝔸 := 𝔸) a ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (hp : p ∈ stdA Fam Fml (((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).pre a g) V) :
    Protocols.ASafe semR app
      (fun _ => {y | y.2.2 ∈ stdA Fam Fml (((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).post a g y.1) y.2.1 ∧
        (k = SEOpD16.alloc → Disjoint (supp (𝔸 := 𝔸) y.1) D)})
      (fun _ => ∅) D V
      (Tree.node (⟨.inl (.inl k), a⟩ : (thrSigF 𝔸 Fml (_root_.SSA.RAV.Atomic.asig 𝔸)).Act) Tree.ret) p := by
  cases k with
  | read =>
    have hp' : p ∈ ptsTo Fam Fml a g V := proof_mem_ptsTo_iff.2 hp
    refine RSafeX.conseq (Protocols.ATriple.read (s := D) (ha (mem_supp_self a)) D V p subset_rfl hV hp')
      (fun _ y hy => ?_) fun _ => subset_rfl
    obtain ⟨x, V', p'⟩ := y
    obtain ⟨pa, pb, hj, ⟨hx, rfl⟩, hb⟩ := hy
    obtain rfl : pb = p' := join_func (join_comm (join_emp pb)) hj
    obtain ⟨m', rfl, he', hc'⟩ := proof_mem_ptsTo_iff.1 hb
    exact ⟨⟨m', rfl, ⟨hx, he'⟩, hc'⟩, fun e => by cases e⟩
  | write =>
    obtain ⟨m, rfl, ⟨v', he⟩, hc⟩ := hp
    have hs : supp (𝔸 := 𝔸) a = supp a.1 ∪ supp a.2 := supp_prod a.1 a.2
    have hl : a.1 ∈ D := ha (by rw [hs]; exact Finset.mem_union_left _ (mem_supp_self a.1))
    have hw : supp (𝔸 := 𝔸) a.2 ⊆ D := fun c hc' => ha (by
      rw [hs]
      exact Finset.mem_union_right _ hc')
    refine RSafeX.conseq (Protocols.ATriple.write (s := D) (v := v') hl hw D V _ subset_rfl hV
      (proof_mem_ptsTo_iff.2 ⟨m, rfl, he, hc⟩)) (fun _ y hb => ?_) fun _ => subset_rfl
    exact ⟨proof_mem_ptsTo_iff.1 hb, fun e => by cases e⟩
  | alloc =>
    obtain rfl : p = emp := proof_eq_emp_of_mem_stdA hp
    refine RSafeX.conseq (Protocols.aSafe_alloc ha hV) (fun _ y hy => ?_) fun _ => subset_rfl
    obtain ⟨x, V', p'⟩ := y
    obtain ⟨hb, hx⟩ := hy
    refine ⟨proof_mem_ptsTo_iff.1 hb, fun _ => ?_⟩
    show Disjoint (supp (𝔸 := 𝔸) (x : 𝔸)) D
    rw [supp_name]
    exact Finset.disjoint_singleton_left.2 hx
  | free =>
    obtain ⟨m, rfl, ⟨v', he⟩, hc⟩ := hp
    refine RSafeX.conseq (Protocols.ATriple.free (s := D) (v := v') (ha (mem_supp_self a)) D V _ subset_rfl
      hV (proof_mem_ptsTo_iff.2 ⟨m, rfl, he, hc⟩)) (fun _ y hy => ?_) fun _ => subset_rfl
    obtain ⟨x, V', p'⟩ := y
    obtain ⟨-, rfl⟩ := hy
    exact ⟨proof_emp_mem_stdA V', fun e => by cases e⟩
  | flip =>
    obtain rfl : p = emp := proof_eq_emp_of_mem_stdA hp
    refine RSafeX.conseq (Protocols.ATriple.flip (s := D) D V _ subset_rfl hV ⟨trivial, rfl⟩)
      (fun _ y hy => ?_) fun _ => subset_rfl
    obtain ⟨x, V', p'⟩ := y
    obtain ⟨-, rfl⟩ := hy
    exact ⟨proof_emp_mem_stdA V', fun e => by cases e⟩

end Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

theorem proof_inW_op (k : (_root_.SSA.RAV.Atomic.asig 𝔸).Kind) (a : (_root_.SSA.RAV.Atomic.asig 𝔸).Arg k) :
    inW Fam (Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 T.Fml (_root_.SSA.RAV.Atomic.asig 𝔸)).Act) Tree.ret) =
      Tree.node (⟨.inl (.inl k), a⟩ : (thrSigF 𝔸 T.Fml (gsigW 𝔸 Fam)).Act) Tree.ret :=
  (Tree.relabel_act _ _ k a Tree.ret).trans
    (congrArg (Tree.node _) (funext fun r => Tree.relabel_ret _ _ r))

theorem proof_act_bind_inW (k : sig.EOp) (a : (interp 𝔸 Fam).ty (sig.esrc k)) {X : Type}
    (d : (interp 𝔸 Fam).ty (sig.etrg k) → T.Tr X) :
    Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) ((interp 𝔸 Fam).act k a)) d =
      Tree.bind (inW Fam (Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 T.Fml (_root_.SSA.RAV.Atomic.asig 𝔸)).Act) Tree.ret))
        d :=
  (act_bind k a d).trans
    ((congrArg (fun c => Tree.bind c d) (proof_inW_op (T := T) k a)).trans
      ((Tree.bind_node _ _ d).trans
        (congrArg (Tree.node _) (funext fun x => Tree.ret_bind x d)))).symm

theorem proof_curC_mem {V : RA.View 𝔸} {m : Mem 𝔸} (h : Cur V m) :
    CurC V ((m, emp) : CMem 𝔸 Fam) :=
  ⟨h, fun l c e => by
    have e' : (FMap.empty : FMap 𝔸 (ACell Fam)).val l = some c := e
    rw [FMap.val_empty] at e'
    cases e'⟩

theorem proof_aPart_stepK {l : sig.LTy} {Post : Ref.PostL T l} {X : Type} [Nominal 𝔸 X]
    {c : Tree (thrSigF 𝔸 T.Fml (_root_.SSA.RAV.Atomic.asig 𝔸)).R X} {d : X → T.Tr ((interp 𝔸 Fam).lab l)}
    {Q₁ : RPostQ 𝔸 (CMem 𝔸 Fam) T.Fml X} {D : Finset 𝔸} {V : RA.View 𝔸}
    {q : LPart 𝔸 (CMem 𝔸 Fam) T.Fml} {r₁ r₂ : APart 𝔸 Fam T.Fml} {sd : Finset 𝔸}
    (hc : Protocols.ASafe ((erasure 𝔸 Fam).semUp T.sem) app Q₁ (fun _ => ∅) D V c r₁)
    (hj : Join r₁ r₂ q.1) (hcur : CurC V r₂.1) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hds : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hk : ∀ (D' : Finset 𝔸) (x : X) (V' : RA.View 𝔸) (p₁ p' : APart 𝔸 Fam T.Fml), D ⊆ D' →
      supp (𝔸 := 𝔸) x ⊆ D' → supp (𝔸 := 𝔸) V' ⊆ D' → (x, V', p₁) ∈ Q₁ D' → Join p₁ r₂ p' →
      CurC V' r₂.1 → supp (𝔸 := 𝔸) p' ⊆ D' →
      (aPart T app).safe Post D' (d x) (V', (p', q.2))) :
    (aPart T app).safe Post D (Tree.bind (inW Fam c) d) (V, q) := by
  have h1 : ASafeW ((erasure 𝔸 Fam).semUp T.sem) app Q₁ (fun _ => ∅) D V (inW Fam c) r₁ :=
    aSafeW_inW_iff.2 hc
  have h2 := RSafeX.frame_sem machWC_viewGrows
    (F := fun V' => {r : APart 𝔸 Fam T.Fml | r = r₂ ∧ CurC V' r.1})
    (fun _ _ hVV _ hr => ⟨hr.1, curC_mono hr.2 hVV⟩) h1 hj ⟨rfl, hcur⟩
  have h3 := RSafeX.names cmem_w1 atFam_names.ghost h2 hqD
  show ASafeW ((erasure 𝔸 Fam).semUp T.sem) app _ _ D V _ q.1
  refine RSafeX.bind hds hsd (RSafeX.conseq h3 (fun _ => subset_rfl) fun _ y hy => ?_)
    fun D' x V' p' hDD hx hV' hm => ?_
  · obtain ⟨⟨p, f', -, hp, -⟩, -⟩ := hy
    exact hp.elim
  · obtain ⟨⟨p₁, f', hjp, hQ, rfl, hcf⟩, hp'D⟩ := hm
    exact hk D' x V' p₁ p' hDD (Machine.supported_ret_subset hx) hV' hQ hjp hcf hp'D

theorem proof_aPart_old (k : SEOpD16) : (aPart T app).OpAt (oldSpec 𝔸 Fam k) (k = SEOpD16.alloc) :=
  fun {Γ l Post} v e {F γ d} hds hr ρ hq D hD hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ :
      CurC V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change (((erasure 𝔸 Fam).eraseP q.1, q.2) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈ _ at hq
  obtain ⟨q₁, f, ⟨hpre, htok, hobs⟩, hf, hj⟩ := hq
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, -, -⟩ :=
    Ref.Kn.split_erasure (Er := erasure 𝔸 Fam) hcur hqD hj.1
  -- the part of the precondition: a memory, no cell, no token
  have ec : r₁.1.2 = emp :=
    (congrArg (fun z : Part 𝔸 (StW 𝔸 Fam) T.Fml => z.1.2) e1).trans hpre.2
  have et : r₁.2 = emp := (congrArg Prod.snd e1).trans htok
  have em : erase r₁.1.1 = q₁.1.1.1 :=
    congrArg (fun z : Part 𝔸 (StW 𝔸 Fam) T.Fml => z.1.1) e1
  have hr₁ : r₁ ∈ stdA Fam T.Fml
      (((_root_.SSA.Designated.SC.Std.specs 𝔸).sp k).pre ((interp 𝔸 Fam).val v γ) ((interp 𝔸 Fam).val e γ)) V :=
    ⟨r₁.1.1, Prod.ext (Prod.ext rfl ec) et, by rw [em]; exact hpre.1, c1.1⟩
  have h0 := proof_aSafe_std (semR := (erasure 𝔸 Fam).semUp T.sem) (app := app) k
    ((Ref.supp_val v γ).trans hD) hVD hr₁
  have key := proof_aPart_stepK (Post := Post) (d := d) (q := (q.1, q.2)) h0 hjr c2 hqD hds hD
    fun D' x V' p₁ p' hDD hx hV' hQ hjp hcf hp'D => by
      obtain ⟨⟨m', rfl, hpost, hc'⟩, hfr⟩ := hQ
      refine hr x (fun hk => (hfr hk).mono_right hD) (V', (p', q.2)) ?_ D' ?_
        ⟨(curC_join hjp.1).2 ⟨proof_curC_mem hc', hcf⟩, hV', hp'D⟩
      · refine ⟨((((over 𝔸).erase m', emp), emp), Obs.none), f, ⟨⟨hpost, rfl⟩, rfl, rfl⟩, hf,
          ?_, ?_⟩
        · have h := (erasure 𝔸 Fam).eraseP_join hjp
          rw [e2] at h
          exact h
        · have h := hj.2
          rw [hobs] at h
          exact h
      · exact (Finset.subset_of_eq (supp_prod (𝔸 := 𝔸) γ x)).trans
          (Finset.union_subset (hD.trans hDD) hx)
  rw [proof_act_bind_inW]
  exact key

end RAV.Atomic

end SSA.Designated

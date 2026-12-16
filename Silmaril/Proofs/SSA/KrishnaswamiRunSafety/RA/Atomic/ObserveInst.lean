module

public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.ObserveInst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/ObserveInst.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem proof_ptsFam_functional (d : 𝔸) : (ptsFam d).Functional := by
  intro w w₁ p₁ w₂ p₂ a₁ a₂ h1 h2 hp1 hp2
  obtain rfl : p₁ = Heap.single d a₁ := hp1
  obtain rfl : p₂ = Heap.single d a₂ := hp2
  have e1 : w.val d = some a₁ :=
    Heap.join_val (join_comm h1) (by rw [Heap.single_val]; simp)
  have e2 : w.val d = some a₂ :=
    Heap.join_val (join_comm h2) (by rw [Heap.single_val]; simp)
  exact Option.some.inj (e1.symm.trans e2)

omit [Infinite 𝔸] in
theorem proof_smul_ptsFam (π : FinPerm 𝔸) (d : 𝔸) : π • ptsFam d = ptsFam (π d) := by
  ext y w
  rw [SSA.Fam.smul_sat]
  show w ∈ π • ({Heap.single d (π⁻¹ • y)} : Set (Heap 𝔸)) ↔ w ∈ ({Heap.single (π d) y} : Set _)
  rw [Set.smul_set_singleton, Heap.smul_single, smul_inv_smul]

theorem proof_erase_single (d : 𝔸) (h : Hist 𝔸) :
    (over 𝔸).erase (FMap.single d ⟨h⟩ : Mem 𝔸) = Heap.single d h.lastVal := by
  refine Heap.ext_val (funext fun a => ?_)
  show ((FMap.single d (⟨h⟩ : Excl (Hist 𝔸))).val a).map _ = _
  rw [Heap.single_val]
  by_cases e : a = d
  · subst e
    simp [FMap.single]
  · simp [FMap.single, e]

omit [Infinite 𝔸] in
theorem proof_smul_obsK (π : FinPerm 𝔸) (d : 𝔸) : π • obsK Fml d = obsK Fml (π d) := by
  have e : π • newlockAt Fml = newlockAt (𝔸 := 𝔸) Fml := smul_opA π _ _
  exact (smul_bind_of π (d' := fun _ => Tree.ret (π d)) fun _ => Tree.smul_ret π d).trans
    (congrArg (fun t => Tree.bind t fun _ => Tree.ret (π d)) e)

omit [Infinite 𝔸] in
theorem proof_smul_obsC (π : FinPerm 𝔸) (d : 𝔸) : π • obsC Fml d = obsC Fml (π d) := by
  have e : π • opA Fml (.inl SEOpD16.alloc) (Val.num 0) =
      opA (𝔸 := 𝔸) Fml (.inl SEOpD16.alloc) (Val.num 0) := smul_opA π _ _
  exact (smul_bind_of π (d' := fun _ => obsK Fml (π d)) fun _ => proof_smul_obsK π d).trans
    (congrArg (fun t => Tree.bind t fun _ => obsK Fml (π d)) e)

theorem proof_smul_obsNode (π : FinPerm 𝔸) (d : 𝔸) :
    π • obsNode Fam Fml d = obsNode Fam Fml (π d) := by
  refine (Tree.smul_op π ((⟨.inl (.inr (.observe (.base .val))), liftW Fam (ptsFam d)⟩ :
    (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).Act))).trans ?_
  show Tree.op (R := (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R)
      ⟨.inl (.inr (.observe (.base .val))), π • liftW Fam (ptsFam d)⟩ = _
  rw [smul_liftW, proof_smul_ptsFam]
  rfl

omit [Infinite 𝔸] in
theorem proof_smul_lkK (π : FinPerm 𝔸) (c k : 𝔸) : π • lkK Fml c k = lkK Fml (π c) (π k) := by
  unfold lkK
  rw [smul_seq, smul_lockAt, Tree.smul_ret]
  rfl

omit [Infinite 𝔸] in
theorem proof_smul_lkC (π : FinPerm 𝔸) (c : 𝔸) : π • lkC Fml c = lkC Fml (π c) := by
  have e : π • newlockAt Fml = newlockAt (𝔸 := 𝔸) Fml := smul_opA π _ _
  exact (smul_bind_of π (d' := fun k => lkK Fml (π c) k) fun k => proof_smul_lkK π c k).trans
    (congrArg (fun t => Tree.bind t fun k => lkK Fml (π c) k) e)

theorem proof_smul_lkTail (π : FinPerm 𝔸) (k c : 𝔸) :
    π • lkTail Fam Fml k c = lkTail Fam Fml (π k) (π c) := by
  have e : π • inW Fam (unlockAt Fml k) = inW Fam (unlockAt Fml (π k)) := by
    unfold inW
    rw [Tree.smul_relabel]
    exact congrArg _ (smul_opA π _ _)
  unfold lkTail
  rw [Tree.smul_bind, proof_smul_obsNode]
  congr 1
  funext x
  rw [Tree.smul_bind, e]
  congr 1
  funext _
  rw [Tree.smul_ret, smul_inv_smul]

omit [Nominal 𝔸 Fml] in
theorem proof_lkTail_eq (k c : 𝔸) :
    lkTail Fam Fml k c =
      Tree.node (R := (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R)
        ⟨.inl (.inr (.observe (.base .val))), liftW Fam (ptsFam c)⟩ fun x =>
          Tree.bind (inW Fam (unlockAt Fml k)) fun _ => Tree.ret x := by
  refine (Tree.bind_node (R := (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R)
    ⟨.inl (.inr (.observe (.base .val))), liftW Fam (ptsFam c)⟩ Tree.ret _).trans ?_
  congr 1
  funext x
  exact Tree.ret_bind _ _

namespace FlipSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} (S : FlipSem semR app)
  {s : Finset 𝔸}

include S in
theorem proof_obsK_triple {d c : 𝔸} (hd : d ∈ s) :
    Protocols.ATriple semR app s (vstar (bitAt Fam Fml c) (ptsTo Fam Fml d (Val.num 7))) (obsK Fml d)
      (S.obsPost) := by
  refine Protocols.ATriple.bind
    (fun π hπ _ => (Tree.smul_ret π d).trans (congrArg Tree.ret (hπ d (Finset.mem_coe.2 hd))))
    (((S.lock c).newlock_protocol S.mono (S.fam_precise c)).frame (ptsTo_mono d (Val.num 7))) fun k => ?_
  refine (Protocols.ATriple.ret (B := S.obsPost) (x := d) ?_).conseq subset_rfl
    (fun V p hp => ⟨k, c, hp⟩) fun _ _ => subset_rfl
  rw [supp_name]
  exact Finset.singleton_subset_iff.2 (Finset.mem_union_left _ hd)

include S in
theorem proof_obsC_triple {d : 𝔸} (hd : d ∈ s) :
    Protocols.ATriple semR app s (ptsTo Fam Fml d (Val.num 7)) (obsC Fml d) (S.obsPost) := by
  refine Protocols.ATriple.bind (M := fun c => vstar (ptsTo Fam Fml c (Val.num 0))
      (ptsTo Fam Fml d (Val.num 7))) (fun π hπ _ => (proof_smul_obsK π d).trans (congrArg (obsK Fml) (hπ d (Finset.mem_coe.2 hd))))
    (((Protocols.ATriple.alloc (by rw [Val.supp_num]; exact Finset.empty_subset s)).frame
      (ptsTo_mono d (Val.num 7))).conseq subset_rfl
      (fun V p hp => ⟨emp, p, join_comm (join_emp p), ⟨trivial, rfl⟩, hp⟩)
      fun _ _ => subset_rfl) fun c => ?_
  exact (S.proof_obsK_triple (Finset.mem_union_left _ hd)).conseq subset_rfl
    (fun V p ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, ⟨Val.num 0, Or.inl rfl, ha⟩, hb⟩)
    fun _ _ => subset_rfl

include S in
theorem proof_obsPre_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (obsPre Fml) (S.obsPost) := by
  refine Protocols.ATriple.bind (M := fun d : 𝔸 => ptsTo Fam Fml d (Val.num 7))
    (fun π _ d => proof_smul_obsC π d)
    (Protocols.ATriple.alloc (by rw [Val.supp_num]; exact Finset.empty_subset s)) fun d => ?_
  have hd : (d : 𝔸) ∈ supp (𝔸 := 𝔸) (d : 𝔸) := by
    rw [supp_name]
    exact Finset.mem_singleton_self _
  exact S.proof_obsC_triple (Finset.mem_union_right _ hd)

include S in
theorem proof_obsAt_safe {D : Finset 𝔸} {V : RA.View 𝔸} (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    ASafeW semR app (fun _ => {y : Val 𝔸 × RA.View 𝔸 × APart 𝔸 Fam Fml | y.1 = Val.num 7})
      (fun _ => ∅) D V (obsAt Fam Fml) emp := by
  refine RSafeX.bind (sd := ∅) (fun π _ d => proof_smul_obsNode π d) (Finset.empty_subset D)
    ((S.proof_obsPre_triple (s := ∅)).inW (Finset.empty_subset D) hV ⟨trivial, rfl⟩)
    fun D' d V' p' _ hx hV' hm => ?_
  have hd : (d : 𝔸) ∈ D' := by
    have h := supp_subset (𝔸 := 𝔸) (x := (d : 𝔸)) (t := D') fun π hπ =>
      Tree.ret_inj ((Tree.smul_ret π d).symm.trans (hx π hπ))
    rw [supp_name] at h
    exact Finset.singleton_subset_iff.1 h
  obtain ⟨k, c, a, b, hj, ⟨cl, -, -, -, rfl⟩, ⟨h, hv, -, -, rfl⟩⟩ := hm
  have e1 : p'.1.1 = FMap.single d ⟨h⟩ :=
    (join_func (join_comm (join_emp _)) hj.1.1).symm
  have e2 : (over 𝔸).erase p'.1.1 = Heap.single d (Val.num 7) := by
    rw [e1, proof_erase_single, hv]
  have hp : ∃ w₀ q : StW 𝔸 Fam, Join w₀ q ((over 𝔸).erase p'.1.1, p'.1.2) ∧
      q ∈ (liftW Fam (ptsFam d)).sat (Val.num 7) :=
    ⟨(emp, p'.1.2), ((over 𝔸).erase p'.1.1, emp), ⟨join_comm (join_emp _), join_emp _⟩,
      Set.mem_singleton_iff.2 e2⟩
  refine aSafeW_observe (x₀ := Val.num 7) (liftW_functional (proof_ptsFam_functional d))
    (liftW_noCell _) (fun π hπ => ?_) hV' hp fun D'' _ => ?_
  · exact (proof_smul_obsNode π d).trans (congrArg (obsNode Fam Fml) (hπ d (Finset.mem_coe.2 hd)))
  · refine rSafeX_ret_iff.2 ⟨fun π _ => ?_, ?_, rfl⟩
    · rw [Tree.smul_ret]
      rfl
    · exact hV'.trans ‹D' ⊆ D''›

include S in
theorem proof_lkK_triple {c k : 𝔸} (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (atTok Fml 1 k (S.fam c)) (lkK Fml c k) (S.lkPost) := by
  refine Protocols.ATriple.bind
    (fun π hπ _ => (Tree.smul_ret π (k, c)).trans (congrArg Tree.ret
      (Prod.ext (hπ k (Finset.mem_coe.2 hk)) (hπ c (Finset.mem_coe.2 hc)))))
    ((S.lock c).lock_protocol S.mono hk) fun _ => ?_
  refine Protocols.ATriple.ret (B := S.lkPost) (x := (k, c)) ?_
  rw [supp_prod, supp_name, supp_name]
  exact Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ hk))
    (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ hc))

include S in
theorem proof_lkC_triple {c : 𝔸} (hc : c ∈ s) :
    Protocols.ATriple semR app s (bitAt Fam Fml c) (lkC Fml c) (S.lkPost) := by
  refine Protocols.ATriple.bind (M := fun k : 𝔸 => atTok Fml 1 k (S.fam c))
    (fun π hπ k => (proof_smul_lkK π c k).trans
      (congrArg (fun c' => lkK Fml c' (π k)) (hπ c (Finset.mem_coe.2 hc))))
    ((S.lock c).newlock_protocol S.mono (S.fam_precise c)) fun k => ?_
  have hk : (k : 𝔸) ∈ supp (𝔸 := 𝔸) (k : 𝔸) := by
    rw [supp_name]
    exact Finset.mem_singleton_self _
  exact S.proof_lkK_triple (Finset.mem_union_right _ hk) (Finset.mem_union_left _ hc)

include S in
theorem proof_lkPre_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (lkPre Fml) (S.lkPost) := by
  refine Protocols.ATriple.bind (M := fun c : 𝔸 => bitAt Fam Fml c) (fun π _ c => proof_smul_lkC π c)
    ((Protocols.ATriple.alloc (by rw [Val.supp_num]; exact Finset.empty_subset s)).conseq subset_rfl
      (fun _ => subset_rfl) fun c V p hp => ⟨Val.num 0, Or.inl rfl, hp⟩) fun c => ?_
  have hc : (c : 𝔸) ∈ supp (𝔸 := 𝔸) (c : 𝔸) := by
    rw [supp_name]
    exact Finset.mem_singleton_self _
  exact S.proof_lkC_triple (Finset.mem_union_right _ hc)

include S in
theorem proof_obsLock_safe {D : Finset 𝔸} {V : RA.View 𝔸} (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    ASafeW semR app
      (fun _ => {y : Val 𝔸 × RA.View 𝔸 × APart 𝔸 Fam Fml | y.1 = Val.num 0 ∨ y.1 = Val.num 1})
      (fun _ => ∅) D V (obsLock Fam Fml) emp := by
  refine RSafeX.bind (sd := ∅) (fun π _ kc => proof_smul_lkTail π kc.1 kc.2) (Finset.empty_subset D)
    ((S.proof_lkPre_triple (s := ∅)).inW (Finset.empty_subset D) hV ⟨trivial, rfl⟩)
    fun D' kc V' p' _ hx hV' hm => ?_
  obtain ⟨k, c⟩ := kc
  have hkc : supp (𝔸 := 𝔸) ((k, c) : 𝔸 × 𝔸) ⊆ D' := supp_subset fun π hπ =>
    Tree.ret_inj ((Tree.smul_ret π (k, c)).symm.trans (hx π hπ))
  rw [supp_prod, supp_name, supp_name] at hkc
  have hk : k ∈ D' := hkc (Finset.mem_union_left _ (Finset.mem_singleton_self k))
  have hc : c ∈ D' := hkc (Finset.mem_union_right _ (Finset.mem_singleton_self c))
  have hm' : p' ∈ vstar (atTok Fml 1 k (S.fam c)) (bitAt Fam Fml c) V' := hm
  obtain ⟨a, b, hj, ⟨cl, -, -, -, rfl⟩, bv, hbv, h, hv, -, -, rfl⟩ := hm
  have e1 : p'.1.1 = FMap.single c ⟨h⟩ :=
    (join_func (join_comm (join_emp _)) hj.1.1).symm
  have e2 : (over 𝔸).erase p'.1.1 = Heap.single c bv := by
    rw [e1, proof_erase_single, hv]
  have hp : ∃ w₀ q : StW 𝔸 Fam, Join w₀ q ((over 𝔸).erase p'.1.1, p'.1.2) ∧
      q ∈ (liftW Fam (ptsFam c)).sat bv :=
    ⟨(emp, p'.1.2), ((over 𝔸).erase p'.1.1, emp), ⟨join_comm (join_emp _), join_emp _⟩,
      Set.mem_singleton_iff.2 e2⟩
  have hsup : Supports (↑D' : Set 𝔸) (lkTail Fam Fml k c) := fun π hπ =>
    (proof_smul_lkTail π k c).trans (by rw [hπ k (Finset.mem_coe.2 hk), hπ c (Finset.mem_coe.2 hc)])
  have hbs : ∀ (D₀ : Finset 𝔸), Supports (↑D₀ : Set 𝔸)
      (Tree.ret bv : Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R (Val 𝔸)) := fun D₀ π _ => by
    rw [Tree.smul_ret]
    rcases hbv with rfl | rfl <;> rfl
  show ASafeW semR app _ _ D' V' (lkTail Fam Fml k c) p'
  rw [proof_lkTail_eq] at hsup ⊢
  refine aSafeW_observe (x₀ := bv) (liftW_functional (proof_ptsFam_functional c)) (liftW_noCell _)
    hsup hV' hp fun D'' hD'' => ?_
  refine RSafeX.bind (sd := ∅) (fun π hπ _ => hbs ∅ π hπ) (Finset.empty_subset D'')
    (((S.lock c).unlock_protocol S.mono (q := 1) (s := {k}) (Finset.mem_singleton_self k)).inW
      (Finset.singleton_subset_iff.2 (hD'' hk)) (hV'.trans hD'') hm')
    fun D₃ _ V₃ p₃ _ _ hV₃ _ => ?_
  exact rSafeX_ret_iff.2 ⟨hbs D₃, hV₃, hbv⟩

end FlipSem

theorem proof_obsAt_exits {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : Val 𝔸}
    (hx : RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget (obsAt (Counting.IFam 𝔸) (Counting.IFml 𝔸))), Views.init V) m N x V' m') :
    x = Val.num 7 := by
  obtain ⟨N₁, x₁, V₁, m₁, D₁, p₁, heq, -, hQ⟩ :=
    aSafeW_exits (D := supp (Counting.wholeOf m) ∪ supp V) (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl) ((Counting.flipSem (𝔸 := 𝔸)).proof_obsAt_safe Finset.subset_union_right)
      (join_comm (join_emp (Counting.wholeOf m))) rfl rfl rfl Finset.subset_union_left hx
  exact CASUse.num_of_res heq hQ

theorem proof_obsLock_exits_bit {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : Val 𝔸}
    (hx : RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget (obsLock (Counting.IFam 𝔸) (Counting.IFml 𝔸))), Views.init V) m N x V' m') :
    x = Val.num 0 ∨ x = Val.num 1 := by
  obtain ⟨N₁, x₁, V₁, m₁, D₁, p₁, heq, -, hQ⟩ :=
    aSafeW_exits (D := supp (Counting.wholeOf m) ∪ supp V) (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl) ((Counting.flipSem (𝔸 := 𝔸)).proof_obsLock_safe Finset.subset_union_right)
      (join_comm (join_emp (Counting.wholeOf m))) rfl rfl rfl Finset.subset_union_left hx
  exact bit_of_res heq hQ

end Atomic

end RAV

end SSA

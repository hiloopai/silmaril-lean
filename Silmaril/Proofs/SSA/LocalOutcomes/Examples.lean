module

public import Silmaril.SSA.LocalOutcomes.Thms
public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine Heap GhostHeap InhalePar
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- No additional locality axiom is needed for Krishnaswami's standard model. -/
theorem Proofs.standard_i9 {sg : Ref.Specs (Std.model 𝔸)}
    (hv : ∀ f, (sg.sp f).Valid (sg.fresh f)) : I9 sg := by
  exact i9_of_localAct Std.equivariant Heap.w1 hv Std.localAct

/-- Two heap allocations commute even if the continuation uses both
fresh addresses. Results stay in their original slots. -/
theorem Proofs.alloc_alloc (v v' : Val 𝔸) {Z : Type} [Nominal 𝔸 Z]
    (r : 𝔸 → 𝔸 → Tree (heapSig 𝔸).R Z) {s : Finset 𝔸}
    (hr : FunSupports (↑s : Set 𝔸) (fun p : 𝔸 × 𝔸 => r p.1 p.2)) :
    let alloc := fun a => Tree.op (ActSig.Act.mk (S := heapSig 𝔸) HKind.alloc a)
    (heapMachine 𝔸).Agree ((alloc v).bind fun x => (alloc v').bind fun y => r x y)
      ((alloc v').bind fun y => (alloc v).bind fun x => r x y) Set.univ := by
  let a := fun v => ActSig.Act.mk (S := heapSig 𝔸) HKind.alloc v
  have hl : ∀ v, Local (heapMachine 𝔸) (Tree.op (a v)) Set.univ := by
    intro v p _
    exact of_localAct heap_equivariant (heap_localAct _) (by rw [step_alloc]; simp)
  have hn : ∀ v p, ∃ o, (heapMachine 𝔸).ExitsTo (Tree.op (a v)) p o := by
    intro v p
    obtain ⟨l, hf⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) p ∪ supp v)
    rw [Finset.mem_union, not_or] at hf
    exact ⟨_, exitsTo_op_iff.mpr ⟨_, step_alloc v p, l, hf.1, hf.2, rfl⟩⟩
  have H := commute heap_equivariant heap_noInvent Heap.w1
    (Tree.supports_op (supp_supports (a v))) (Tree.supports_op (supp_supports (a v')))
    (r := r) hr (hl v) (hl v') (fun p _ => Or.inr (hn v p)) (fun p _ => Or.inr (hn v' p))
  exact H.mono (fun p _ => ⟨p, emp, trivial, trivial, join_emp p⟩)

private theorem drop_step {a : (GS 𝔸).Act} {w u : Heap 𝔸} {x : (GS 𝔸).R a}
    (hs : (HM 𝔸).step a w = some {Res.mk ∅ (x, u)})
    {c : Tree (GS 𝔸).R Unit} (hc : Tree.FinSupp 𝔸 c) :
    (HM 𝔸).out (Tree.node a fun _ => c) w = (HM 𝔸).out c u := by
  obtain ⟨s, hs'⟩ := hc
  rw [Tree.node_eq_bind]
  exact out_op_bind_uniq (withGhost_equivariant heap_equivariant)
    (withGhost_noInvent heap_noInvent Heap.w1) (sd := s) (fun π hf _ => hs' π hf) hs

private theorem free_start {k l : 𝔸} (hne : k ≠ l) :
    (HM 𝔸).step (freeA l) (hStart k l) = some {Res.mk ∅ (Tick.tick, single k (Val.num 0))} := by
  rw [step_freeA, ite_eq_left (show l ∈ (hStart k l).dom by simp [hStart]), hStart,
    erase_set (by simpa [single_dom] using hne.symm)]
  rfl

private theorem unframed_havoc {k l : 𝔸} (hne : k ≠ l) :
    (HM 𝔸).out (havocT k l) (single k (Val.num 0)) =
      some {some (Res.mk ∅ ((), single k (Val.num 0))), some (Res.mk ∅ ((), hTwo k l))} := by
  have hs := step_exhA_eq (havocFam_determinate hne) (mem_havocFam.mpr (Or.inl rfl))
    (join_comm (join_emp (single k (Val.num 0))))
  rw [havocT, drop_step hs (Tree.finSupp_node_const _ (Tree.finSupp_ret ()))]
  have ho : (HM 𝔸).out (Tree.node (GhostHeap.inhA (havocFam k l)) fun _ => Tree.ret ()) emp =
      some (some '' inhaleSet (havocFam k l) emp) := out_op (step_inhA (havocFam k l) emp)
  rw [inhale_after, Set.image_insert_eq, Set.image_singleton] at ho
  exact ho

/-- Theory §6.4. Havoc can recreate a cell already held by the
frame. Even the universal compatibility clause fails. -/
theorem Proofs.havoc_not_framed {k l : 𝔸} (hne : k ≠ l) :
    ¬ Framed (HM 𝔸) (havocT k l) (single k (Val.num 0)) := by
  rintro ⟨O, eq, H⟩
  rw [unframed_havoc hne] at eq
  have hf := (H _ _ (join_comm (join_start hne))).1
  rw [← Option.some.inj eq] at hf
  obtain ⟨w, j⟩ := hf ∅ () (hTwo k l) (by simp) (by simp)
  exact Finset.disjoint_left.mp j.1 (show l ∈ (hTwo k l).dom by simp [hTwo]) (by simp [single_dom])

/-- Theory §6.5. Both orders run. Freeing the frame cell first
enables a second, genuinely distinct nominal outcome. -/
theorem Proofs.havoc_free {k l : 𝔸} (hne : k ≠ l) :
    let a := Res.mk (∅ : Finset 𝔸) ((), single k (Val.num 0))
    let b := Res.mk (∅ : Finset 𝔸) ((), hTwo k l)
    a ≠ b ∧
      (HM 𝔸).out ((havocT k l).bind fun _ => freeT l) (hStart k l) = some {some a} ∧
      (HM 𝔸).out ((freeT l).bind fun _ => havocT k l) (hStart k l) = some {some a, some b} := by
  have ret : Tree.FinSupp 𝔸 (Tree.ret () : Tree (GS 𝔸).R Unit) := Tree.finSupp_ret ()
  refine ⟨?_, ?_, ?_⟩
  · intro eq
    exact hTwo_ne hne (congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty eq.symm).1)
  · have ex := step_exhA_eq (havocFam_determinate hne) (mem_havocFam.mpr (Or.inl rfl))
      (join_start hne)
    have hx := (step_inhA (havocFam k l) (single l (Val.num 5))).trans
      (congrArg some (inhale_before hne))
    simp only [havocT, Tree.bind_node, Tree.ret_bind, freeT]
    rw [drop_step ex (Tree.finSupp_node_const _ (Tree.finSupp_node_const _ ret)),
      drop_step hx (Tree.finSupp_node_const _ ret), drop_step (free_start hne) ret, out_ret]
  · have hc : Tree.FinSupp 𝔸 (havocT k l) :=
      Tree.finSupp_node_const _ (Tree.finSupp_node_const _ ret)
    simp only [freeT, Tree.bind_node, Tree.ret_bind]
    rw [drop_step (free_start hne) hc, unframed_havoc hne]

private theorem empty_inhale (w : Heap 𝔸) :
    (HM 𝔸).step (GhostHeap.inhA botFam) w = some ∅ := by
  rw [step_inhA]
  congr 1
  ext o
  simp [inhaleSet, botFam]
  exact id

private theorem block_out (w : Heap 𝔸) (d : Tree (GS 𝔸).R Unit) :
    (HM 𝔸).out (Tree.node (GhostHeap.inhA botFam) fun _ => d) w = some ∅ := by
  have H : ∀ {B c u}, ¬ (HM 𝔸).Step (Tree.node (GhostHeap.inhA botFam) fun _ => d) w B c u := by
    intro B c u hs
    obtain ⟨O, _, st, hm, _⟩ := hs.node_inv
    rw [empty_inhale] at st
    rw [← Option.some.inj st] at hm
    exact hm
  refine out_set.mpr ⟨?_, iff_of_false (by simp) ?_, fun _ => iff_of_false (by simp) ?_⟩
  · intro hf
    rcases faults_node hf with e | ⟨_, _, _, hs, _⟩
    · exact Option.some_ne_none _ ((empty_inhale w).symm.trans e)
    · exact H hs
  · intro hv
    obtain ⟨_, _, _, hs, _⟩ := diverges_node hv
    exact H hs
  · rintro ⟨_, _, _, he, _⟩
    obtain ⟨_, _, _, _, hs, _⟩ := exits_node he
    exact H hs

/-- Blocking and divergence do not commute, even with two local
prefixes. An invalid exhale instead faults. -/
theorem Proofs.block_diverge (w : Heap 𝔸) :
    let b : Tree (GS 𝔸).R Unit := Tree.node (GhostHeap.inhA botFam) fun _ => Tree.ret ()
    let d : Tree (GS 𝔸).R Unit := ⊥
    Local (HM 𝔸) b Set.univ ∧ Local (HM 𝔸) d Set.univ ∧
      (HM 𝔸).out (b.bind fun _ => d) w = some ∅ ∧
      (HM 𝔸).out (d.bind fun _ => b) w = some {none} ∧
      (HM 𝔸).out (Tree.op faultA) w = none := by
  refine ⟨?_, fun p _ => local_bot p, ?_, ?_, ?_⟩
  · intro p _
    have H := fun w : Heap 𝔸 => out_set.mp (block_out w (Tree.ret ()))
    exact ⟨fun _ => (H _).1, fun _ _ he => ((H _).2.2 _ |>.mpr he).elim,
      fun _ _ hd => ((H _).2.1.mpr hd).elim⟩
  · rw [Tree.bind_node, Tree.ret_bind]
    exact block_out w ⊥
  · rw [Tree.bot_bind, out_bot]
  · have hf := faults_op_iff.mpr (step_faultA w)
    simp only [out, hf, ↓reduceIte]

/-- A local nondeterministic computation may both exit and diverge.
Here the port's Boolean choice branches to a return and to bottom. -/
theorem Proofs.choice_may_diverge (w : Heap 𝔸) :
    let a : (heapSig 𝔸).Act := ⟨HKind.ch, Tick.tick⟩
    let c := (Tree.op a).bind fun b : Bool => if b then Tree.ret () else ⊥
    Framed (heapMachine 𝔸) c w ∧ ∃ O, (heapMachine 𝔸).out c w = some O ∧
      none ∈ O ∧ some (Res.mk ∅ ((), w)) ∈ O := by
  let a : (heapSig 𝔸).Act := ⟨HKind.ch, Tick.tick⟩
  let d : Bool → Tree (heapSig 𝔸).R Unit := fun b => if b then Tree.ret () else ⊥
  have hd : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) d := by
    intro π _ b
    cases b
    · exact Tree.smul_bot π
    · exact Tree.smul_ret π ()
  have hQ : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (Set.univ : Set (Bool × Heap 𝔸)) :=
    supports_set fun _ _ _ _ => trivial
  have ht : (heapMachine 𝔸).Triple (Tree.op a) Set.univ Set.univ := by
    apply Triple.op
    intro h _ g u j
    refine ⟨_, step_ch Tick.tick u, ?_⟩
    rintro o (rfl | rfl)
    all_goals exact ⟨∅, _, h, u, rfl, by simp, ⟨∅, hQ, by simp⟩, j, trivial⟩
  have hl : Local (heapMachine 𝔸) ((Tree.op a).bind d) Set.univ := by
    refine local_bind heap_equivariant heap_noInvent Heap.w1 (Tree.supports_op (supp_supports a))
      hd hQ ht (fun p _ => of_localAct heap_equivariant (heap_localAct a) (by rw [step_ch]; simp)) ?_
    intro b p _
    cases b
    · exact local_bot p
    · exact local_ret () p
  have hm := (localAt_iff_framed Heap.w1).mp (hl w trivial)
  have hex : ∀ b : Bool, (heapMachine 𝔸).ExitsTo (Tree.op a) w (Res.mk ∅ (b, w)) := by
    intro b
    refine exitsTo_op_iff.mpr ⟨_, step_ch Tick.tick w, ?_⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨hm, ?_⟩
  obtain ⟨O, eq, _⟩ := hm
  refine ⟨O, eq, ?_, ?_⟩
  · exact (out_set.mp eq).2.1.mpr
      ((hex false).diverges_bind heap_equivariant hd (by simp) (heapMachine 𝔸).diverges_bot)
  · have h := (hex true).bind heap_equivariant heap_noInvent hd (by simp)
      ⟨∅, (), w, .ret _ _, rfl⟩
    rw [Res.nu_empty] at h
    exact ((out_set.mp eq).2.2 _).mpr h

end SSA.LocalOutcomes

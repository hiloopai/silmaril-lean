module

public import Silmaril.SSA.RALockTranslation.ReservedRead.Thms
public import Silmaril.SSA.RALockTranslation.Collision.Thms

/-! Allocation before a loan on Neel Krishnaswami's RA resource
machine. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {l τ x b : A}

private def seed (l : A) (h : Heap A) : WStore A (Val A) :=
  ⟨initial {l} h, initial_wf _ _⟩

omit [Infinite A] in
/-- The first block compiles to one RA allocation. -/
theorem allocate_body (τ : A) :
    body One τ (allocateOne A) = memOp One (⟨.alloc, (τ, .num 1)⟩ : (raSig A (Val A)).Act) := by
  erw [body, embed, lower, allocateOne, Tree.mapSig_op, Tree.mapSig_node]
  refine Tree.node_congr rfl fun _ _ he => ?_
  cases he
  erw [Tree.mapSig_ret]
  rfl

private theorem allocate_seed (hf : b ∉ supp (𝔸 := A) (initial {τ} Heap.empty)) (hn : b ≠ τ) :
    (raLockM A (Val A) One).Exits (body One τ (allocateOne A)) (seed τ Heap.empty) {b} b
      (seed τ (Heap.single b (.num 1))) := by
  let w := initial {τ} (Heap.empty : Heap A)
  let c : Cell A (Val A) := .hist (Hist.empty.add 0 (.num 1, View.zero))
  have hw : w.val τ = some (.view View.zero) := by simp [w, initial]
  have put : w.put b (some c) = initial {τ} (Heap.single b (.num 1)) := by
    refine Store.ext_val (funext fun y => ?_)
    by_cases eq : y = b
    · rw [eq, Store.put_val_self]
      simp [c, initial, Heap.single_val, hn]
    rw [Store.put_val_ne _ _ eq]
    simp [w, initial, Heap.single_val, eq, Heap.empty]
  have step := (RA.step_alloc τ (.num 1) w).trans
    (newStep_some hw (show allocF (.num 1) (.view View.zero) = some c from rfl))
  rw [allocate_body]
  apply mem_exit
  refine step_op_iff.mpr ⟨_, b, sub_step_some (G := wfInv A (Val A)) step,
    mem_subSet.mpr ⟨b, hf, by simp [Val.supp_num], ?_⟩, ?_, ?_, ?_, rfl⟩
  · rw [put]
    rfl
  · erw [supp_prod, Nom.supp_name]
    exact Finset.subset_union_left
  · erw [ActSig.supp_act, supp_prod, Nom.supp_name, Val.supp_num]
    simp [hn]
  rw [Finset.disjoint_singleton_left, StInv.supp_val]
  exact hf

/-- Actual exit of the RA plan with the allocated name as reply.
All binders can avoid an arbitrary finite set, so renaming cannot
repair the alias. The input has just one zero view. -/
theorem allocation_alias_exit (ht : τ ≠ x) (hl : l ≠ x) (htl : τ ≠ l) (D : Finset A) :
    ∃ b n m z, b ≠ n ∧ b ≠ m ∧ n ≠ m ∧ Disjoint {b, n, m} D ∧
      z ∈ scA τ (Heap.single b (.num 1)).val ∧
      (raLockM A (Val A) One).Exits (reservedAllocateThenTake l τ x)
        ⟨initial {τ} Heap.empty, initial_wf _ _⟩ {b, n, m} (.name b) z := by
  let g := cellRegistry l x
  have r := Plan.block (g := g) (τ := τ) (retire := true) [()] [()] ∅ ∅
    (by simp) (by simp) (by simp) (by simp) rfl (supports_headRead x) (by simp)
  obtain ⟨T, sup⟩ := (plan_target r).2
  obtain ⟨b, fresh⟩ := Finset.exists_notMem (D ∪ T ∪ supp (𝔸 := A) (initial {τ} Heap.empty) ∪ {τ, l, x})
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at fresh
  obtain ⟨⟨⟨hD, hT⟩, hf⟩, hb, hbl, hbx⟩ := fresh
  have alloc := allocate_seed hf hb
  let h := Heap.single b (.num 1)
  let k := Heap.single x (.name b)
  have hp : seed τ h ∈ scA τ h.val := initial_sc τ h (by simp [h, Heap.single_val, Ne.symm hb])
  have hq : seed l k ∈ scA l k.val := initial_sc l k (by simp [k, Heap.single_val, hl])
  have hk : k ∈ guard (g.inv ()) := by intro y; simp [k, Heap.single_val]
  have hj : Join (seed τ h) (seed l k) ⟨initial ({τ} ∪ {l}) (h.union k), initial_wf _ _⟩ :=
    initial_join _ _ _ _ (by simp [h, k, ht, htl, hbl, hbx, Finset.disjoint_left])
  have hx : (k.union h).val x = some (.name b) := Heap.union_val_left (by simp [k, Heap.single_val]) _
  obtain ⟨n, m, z, ne, hd, hz, read⟩ := reserved_read_exit hk hp hq hj hx (insert b D)
  have hs : FunSupports (↑T : Set A) (fun _ : A => reservedBlock g τ [()] [()] (headRead x)) :=
    fun π hπ _ => sup π hπ
  have ex := Exits.bind hs alloc (Finset.disjoint_singleton_left.mpr hT) read
  rw [Finset.singleton_union] at ex
  obtain ⟨hn, hd⟩ := Finset.disjoint_insert_right.mp hd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨b, n, m, z, hn.1, hn.2, ne, Finset.disjoint_insert_left.mpr ⟨hD, hd⟩, hz, ex⟩

private theorem alias_excludes_post {z : WStore A (Val A)} (hz : z ∈ scA τ (Heap.single b (.num 1)).val)
    (r : Bool) : (Val.name b, z) ∉ carried (cellRegistry l x) τ r (privateFresh A) (fun _ => ∅) := by
  intro h
  let P := {h | (Val.name b, h) ∈ privateFresh A}
  change z ∈ holding _ _ (if r then star P (zeros A) else P) ∅ at h
  rw [holding_empty] at h
  obtain ⟨k, hk, hw⟩ := h
  have he := Heap.ext_val (sc_unique hw hz)
  have part : ∃ j ∈ P, j.dom ⊆ k.dom := by
    cases r
    · exact ⟨k, hk, Finset.Subset.refl _⟩
    obtain ⟨p, q, hp, _, hj⟩ := hk
    exact ⟨p, hp, by rw [Heap.join_dom hj]; exact Finset.subset_union_left⟩
  obtain ⟨_, ⟨a, rfl, ne⟩, sub⟩ := part
  rw [he, Heap.single_dom, Heap.single_dom] at sub
  exact ne (congrArg Val.name (Finset.mem_singleton.mp (sub (Finset.mem_singleton_self a))).symm)

/-- For both exact and retiring posts, the all-K triple does
not transfer to the balanced RA plan. -/
theorem allocation_ra (ht : τ ≠ x) (hl : l ≠ x) (htl : τ ≠ l) (retire : Bool) :
    ¬ (raLockM A (Val A) One).Triple (reservedAllocateThenTake l τ x)
      (carry (cellRegistry l x) τ retire {Heap.empty} ∅)
      (carried (cellRegistry l x) τ retire (privateFresh A) (fun _ => ∅)) := by
  intro tr
  let g := cellRegistry l x
  let p := seed τ Heap.empty
  have hp : p ∈ carry g τ retire {Heap.empty} ∅ := by
    unfold carry
    rw [holding_empty]
    refine ⟨Heap.empty, ?_, initial_sc _ _ rfl⟩
    cases retire
    · rfl
    exact ⟨emp, emp, rfl, fun _ => .inl rfl, join_emp _⟩
  obtain ⟨b, _, _, z, _, _, _, hd, hz, ex⟩ := allocation_alias_exit ht hl htl {τ}
  have hq := supports_carried (τ := τ) (r := retire) (out := fun _ => ∅)
    (fixed_reserves g ∅) (supports_privateFresh (A := A))
  obtain ⟨s, hj, hpost⟩ := tr.exits hq hp (join_emp _) ex (by simpa [NomSepAlg.supp_emp] using hd)
  rw [join_func (join_emp _) hj] at hpost
  exact alias_excludes_post hz retire hpost

end SSA.RALockTranslation.Proofs

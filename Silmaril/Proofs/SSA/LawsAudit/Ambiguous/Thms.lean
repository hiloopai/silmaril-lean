module

public import Silmaril.SSA.LawsAudit.Ambiguous.Defs

/-!
# Why the ghost laws need side conditions

New witnesses for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§§4.1 and 4.8. See `NOTICES/KrishnaswamiSSA`. Both framed endpoint
triples hold on the standard heap with unrestricted ghost steps.
-/

public section

namespace SSA.LawsAudit.Ambiguous.Proofs

open Nom SepAlg Machine Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "M" => Model.M (model 𝔸)
local notation "H" => Heap 𝔸

/-- These are failures on the unrestricted machine. The pinned concurrent
machine faults at either ambiguous step, even on an inhabited input. -/
theorem rejected (w : H) :
    ¬ (blank 𝔸).Functional ∧ ¬ (blank 𝔸).Determinate ∧
    (model 𝔸).Mt.step (observeA (.base .loc) (blank 𝔸)) w = none ∧
    (model 𝔸).Mt.step (exhaleA (.base .loc) (blank 𝔸)) w = none := by
  have hf : ¬ (blank 𝔸).Functional := by
    obtain ⟨a, b, h⟩ := exists_pair_ne 𝔸
    intro f
    exact h (f (join_emp w) (join_emp w) rfl rfl)
  have hd : ¬ (blank 𝔸).Determinate := fun h => hf h.functional
  exact ⟨hf, hd, only_step_not hf w, only_step_not hd w⟩

private theorem empty_support : supp (𝔸 := 𝔸) (blank 𝔸) = ∅ := by
  apply Finset.subset_empty.mp
  apply supp_subset
  intro π _
  apply Fam.ext
  funext a
  rw [Fam.smul_sat]
  change π • ({emp} : Set H) = {emp}
  rw [Set.smul_set_singleton, NomSepAlg.smul_emp]

private noncomputable def replies (w : H) : Set (Res 𝔸 (𝔸 × H)) :=
  {o | ∃ a, o = Res.mk ({a} \ supp w) (a, w)}

private theorem exhale_eq (w : H) : exhaleSet (blank 𝔸) w = replies w := by
  ext o
  constructor
  · rintro ⟨a, z, p, hj, rfl, rfl⟩
    refine ⟨a, ?_⟩
    rw [join_func hj (join_emp z), empty_support, supp_name, Finset.empty_union]
  · rintro ⟨a, rfl⟩
    refine ⟨a, w, emp, join_emp w, rfl, ?_⟩
    rw [empty_support, supp_name, Finset.empty_union]

private theorem observe_eq (w : H) : observeSet (blank 𝔸) w = replies w := by
  ext o
  constructor
  · rintro ⟨a, _, _, _, _, rfl⟩
    refine ⟨a, ?_⟩
    rw [empty_support, supp_name, Finset.empty_union]
  · rintro ⟨a, rfl⟩
    refine ⟨a, w, emp, join_emp w, rfl, ?_⟩
    rw [empty_support, supp_name, Finset.empty_union]

private theorem enabled (w : H) : orFault (replies w) = some (replies w) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty 𝔸)
  have h : (replies w).Nonempty := ⟨_, a, rfl⟩
  simp [orFault, h.ne_empty]

private theorem ask_step (w : H) : (M).step (exhaleA (.base .loc) (blank 𝔸)) w = some (replies w) := by
  change orFault (exhaleSet (blank 𝔸) w) = some (replies w)
  rw [exhale_eq, enabled]

private theorem see_step (w : H) : (M).step (observeA (.base .loc) (blank 𝔸)) w = some (replies w) := by
  change orFault (observeSet (blank 𝔸) w) = some (replies w)
  rw [observe_eq, enabled]

private theorem kept {X : Type} [Nominal 𝔸 X] (w : H) :
    Supports (↑(supp (𝔸 := 𝔸) w) : Set 𝔸) {v : X × H | v.2 = w} := by
  refine supports_set fun π hp v hv => ?_
  change π • v.2 = w
  rw [show v.2 = w from hv, smul_eq_of_fixes_supp hp]

private theorem frame {h g w : H} (hj : Join h g w) {o : Res 𝔸 (𝔸 × H)}
    (ho : o ∈ replies w) :
    ∃ B x p z, o = Res.mk B (x, z) ∧ Disjoint B (supp g) ∧
      Avoids B {v : 𝔸 × H | v.2 = h} ∧ Join p g z ∧ p = h := by
  obtain ⟨a, rfl⟩ := ho
  have hd : Disjoint ({a} \ supp w) (supp h ∪ supp g) := by
    rw [← Heap.w1 _ _ _ hj]
    exact Finset.sdiff_disjoint
  exact ⟨_, a, h, w, rfl, hd.mono_right Finset.subset_union_right,
    ⟨_, kept h, hd.mono_right Finset.subset_union_left⟩, hj, rfl⟩

private theorem ask_triple (w : H) : (M).Triple (ask 𝔸) {w} {v | v.2 = w} := by
  apply Triple.op
  rintro h rfl g z hj
  exact ⟨_, ask_step z, fun _ ho => frame hj ho⟩

private theorem see_triple (w : H) : (M).Triple (see 𝔸) {w} {v | v.2 = w} := by
  apply Triple.op
  rintro h rfl g z hj
  exact ⟨_, see_step z, fun _ ho => frame hj ho⟩

private theorem eqv : (M).Equivariant := withGhost_equivariant equivariant
private theorem ni : (M).NoInvent := withGhost_noInvent noInvent Heap.w1

private theorem ask_support : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (ask 𝔸) := by
  have h := supports_exhale (Assn.emp : Assn (model 𝔸) [.base .loc]) PUnit.unit
  rw [show supp (𝔸 := 𝔸) (PUnit.unit : (model 𝔸).env []) = ∅ from
    Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)] at h
  exact h

private theorem public_reply (w : H) (x : 𝔸) :
    Res.mk ∅ (x, w) ∈ replies w ↔ x ∈ supp w := by
  constructor
  · rintro ⟨a, e⟩
    obtain ⟨he, hs⟩ := res_eq_empty e.symm (by
      rw [supp_prod, supp_name]
      exact Finset.sdiff_subset.trans Finset.subset_union_left)
    have hx : a = x := congrArg Prod.fst he
    simpa [hx] using Finset.sdiff_eq_empty_iff_subset.mp hs
  · intro h
    exact ⟨x, by rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr h)]⟩

/-- Public witnesses are exactly the names in the current heap's support,
including names stored as values. Other witnesses are private. -/
theorem public_iff (w : H) (x : 𝔸) :
    (M).ExitsTo (ask 𝔸) w (Res.mk ∅ (x, w)) ↔ x ∈ supp w := by
  exact ((outIs_op (ask_step w)).2.2 _).trans (public_reply w x)

private theorem preserves_ret (x : 𝔸) (w : H) :
    (M).Triple (Tree.ret x) {w} {v | v.2 = w} :=
  Triple.ret (kept w) (fun _ hw => hw)

private theorem constant_support (k : 𝔸) :
    FunSupports (↑({k} : Finset 𝔸) : Set 𝔸) (fun _ : 𝔸 => (Tree.ret k : (model 𝔸).T 𝔸)) := by
  intro π hp _
  rw [Tree.smul_ret]
  exact congrArg Tree.ret (hp k (by simp))

private theorem selected (l k : 𝔸) :
    let w := Heap.single l (.num 0)
    (M).ExitsTo ((ask 𝔸).bind fun _ => Tree.ret k) w (Res.mk ∅ (k, w)) := by
  let w := Heap.single l (.num 0)
  have o : (M).ExitsTo (ask 𝔸) w (Res.mk ∅ (l, w)) :=
    (public_iff w l).mpr (by simp [w, Heap.supp_single])
  have p := o.bind eqv ni (constant_support k) (Finset.disjoint_empty_left _)
    (((outIs_ret k w).2.2 _).mpr rfl)
  rwa [Res.nu_empty] at p

private theorem distinct (l k : 𝔸) (h : k ≠ l) :
    k ∉ supp (𝔸 := 𝔸) (Heap.single l (.num 0)) := by
  simp [Heap.supp_single, Val.supp_num, h]

/-- The proposed witness satisfies the footprint. Observation can still
return a different witness. Both triples preserve the original part. -/
theorem observation (l k : 𝔸) (h : k ≠ l) :
    let w := Heap.single l (.num 0)
    w ∈ star ((blank 𝔸).sat k) Set.univ ∧
    (M).Triple (see 𝔸) {w} {v | v.2 = w} ∧
    (M).Triple (Tree.ret k) {w} {v | v.2 = w} ∧
    (M).out (see 𝔸) w ≠ (M).out (Tree.ret k) w := by
  let w := Heap.single l (.num 0)
  refine ⟨⟨emp, w, rfl, Set.mem_univ _, join_comm (join_emp _)⟩, see_triple w, preserves_ret k w, ?_⟩
  intro e
  have t := outIs_op (see_step w)
  have ex := ((out_eq_iff.mp e).2 t.1).1 (Res.mk ∅ (k, w))
  have he := ex.mpr (((outIs_ret k w).2.2 _).mpr rfl)
  exact distinct l k h ((public_reply w k).mp ((t.2.2 _).mp he))

/-- The exhale continuations agree whenever the reply equals the
specified witness, as required by the congruence premise. The prefixes
are both valid and return different sets of outcomes. -/
theorem congruence (l k : 𝔸) (h : k ≠ l) :
    let w := Heap.single l (.num 0)
    let changed := (ask 𝔸).bind fun _ => Tree.ret k
    star ((blank 𝔸).sat k) {w} = {w} ∧
    (∀ x : 𝔸, x = k → (M).Agree (Tree.ret x) (Tree.ret k) {w}) ∧
    (M).Triple (ask 𝔸) {w} {v | v.2 = w} ∧ (M).Triple changed {w} {v | v.2 = w} ∧
    (M).out (ask 𝔸) w ≠ (M).out changed w := by
  let w := Heap.single l (.num 0)
  refine ⟨?_, fun _ e => e ▸ Agree.refl _ _, ask_triple w, ?_, ?_⟩
  · change star {emp} {w} = {w}
    ext u
    constructor
    · rintro ⟨a, b, rfl, rfl, hj⟩
      exact join_func (join_comm hj) (join_emp _)
    · rintro rfl
      exact ⟨emp, w, rfl, rfl, join_comm (join_emp w)⟩
  · exact (ask_triple w).bind eqv ask_support (kept w) (kept w) (fun _ => preserves_ret k w)
  · intro e
    have t := outIs_op (ask_step w)
    have he := (((out_eq_iff.mp e).2 t.1).1 _).mpr (selected l k)
    exact distinct l k h ((public_reply w k).mp ((t.2.2 _).mp he))

private theorem drop_step (l : 𝔸) {g w : H} (hj : Join (Heap.single l (.num 0)) g w) :
    (M).step (exhaleA .unit (ptAnyF l)) w = some {Res.mk ∅ (PUnit.unit, g)} := by
  change orFault (exhaleSet (ptAnyF l) w) = _
  rw [exhaleSet_eq (e := PUnit.unit) (ptAnyF_determinate l) (join_comm hj)
    ⟨.num 0, rfl⟩ Heap.w1, orFault_singleton]
  rfl

private theorem drop_triple (l : 𝔸) :
    (M).Triple (exhaleAnyT l) {Heap.single l (.num 0)} {v | v.2 = emp} := by
  apply Triple.op
  rintro h rfl g w hj
  refine ⟨_, drop_step l hj, ?_⟩
  rintro _ rfl
  exact ⟨∅, PUnit.unit, emp, g, rfl, Finset.disjoint_empty_left _,
    ⟨_, kept emp, Finset.disjoint_empty_left _⟩, join_comm (join_emp g), rfl⟩

private theorem tail_support (l : 𝔸) :
    FunSupports (↑({l} : Finset 𝔸) : Set 𝔸)
      (fun x : 𝔸 => (exhaleAnyT l).bind fun _ => Tree.ret x) := by
  intro π hp x
  rw [Tree.smul_bind, supports_exhaleAnyT (Finset.mem_singleton_self l) π hp]
  simp only [Tree.smul_ret]

private theorem early_returns (l : 𝔸) :
    (M).ExitsTo (early l) (Heap.single l (.num 0)) (Res.mk ∅ (l, emp)) := by
  let w := Heap.single l (.num 0)
  have a : (M).ExitsTo (ask 𝔸) w (Res.mk ∅ (l, w)) :=
    (public_iff w l).mpr (by simp [w, Heap.supp_single])
  have d : (M).ExitsTo (exhaleAnyT l) w (Res.mk ∅ (PUnit.unit, emp)) :=
    ((outIs_op (drop_step l (join_emp w))).2.2 _).mpr rfl
  have ds : FunSupports (↑({l} : Finset 𝔸) : Set 𝔸)
      (fun _ : PUnit => (Tree.ret l : (model 𝔸).T 𝔸)) := fun π hp _ => constant_support l π hp l
  have q := d.bind eqv ni ds (Finset.disjoint_empty_left _)
    (((outIs_ret l emp).2.2 _).mpr rfl)
  rw [Res.nu_empty] at q
  have p := a.bind eqv ni (tail_support l) (Finset.disjoint_empty_left _) q
  rwa [Res.nu_empty] at p

/-- The two independent exhale families remove the same resources
in either order. Only the earlier query can return the key publicly. -/
theorem exchange (l : 𝔸) :
    let w := Heap.single l (.num 0)
    (M).Triple (early l) {w} {v | v.2 = emp} ∧
    (M).Triple (late l) {w} {v | v.2 = emp} ∧
    (M).out (early l) w ≠ (M).out (late l) w := by
  let w := Heap.single l (.num 0)
  have ds := supports_exhaleAnyT (Finset.mem_singleton_self l)
  refine ⟨?_, ?_, ?_⟩
  · exact (ask_triple w).bind eqv ask_support (kept w) (kept emp) fun x =>
      (drop_triple l).bind eqv ds (kept emp) (kept emp) (fun _ => preserves_ret x emp)
  · exact (drop_triple l).bind eqv ds (kept emp) (kept emp) (fun _ => ask_triple emp)
  · intro h
    have es : (M).out (late l) w = (M).out (ask 𝔸) emp :=
      out_op_bind_uniq eqv ni (d := fun _ => ask 𝔸)
        (fun π hp _ => ask_support π hp) (drop_step l (join_emp w))
    have u := outIs_op (ask_step (emp : H))
    have q := (((out_eq_iff'.mp (h.trans es).symm).2 u.1).1 _).mpr (early_returns l)
    have hx := (public_reply emp l).mp ((u.2.2 _).mp q)
    rw [supp_emp] at hx
    exact Finset.notMem_empty _ hx

end SSA.LawsAudit.Ambiguous.Proofs

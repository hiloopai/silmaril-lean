module

public import Silmaril.SSA.MorphismCompleteness.CellLocality

/-!
# Physical and logical cell steps

Specializations of Neel Krishnaswami's framed ghost operations and
prefix composition. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs

open _root_.SSA Nom SepAlg Ref Std HeapTypicality Machine
open HeapTypicality.Reserved (encode decode cell implementation)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

local notation "J" => Implementation.model (implementation N)
local notation "K" => implementation N
local notation "C" => reserved N

variable {Γ : Ctx sig} {k : sig.LTy} {w : Heap N}

theorem equiv : (J).M.Equivariant := withGhost_equivariant Reserved.equivariant

theorem invent : (J).M.NoInvent := withGhost_noInvent Reserved.noInvent Heap.w1

theorem precise (l : Tm sig .pure Γ (.base .loc)) :
    FixIgnores.Precise (occupied K C l) := by
  rintro γ w g p g' q x y h h' ⟨v, rfl⟩ ⟨u, rfl⟩
  exact ⟨rfl, (of_join_single h).2.2.2.trans (of_join_single h').2.2.2.symm⟩

theorem functional (l : Tm sig .pure Γ (.base .loc)) (γ : (implementation N).model.env Γ) :
    ((point K C (l.wk (B := (.base SBase.val : sig.Ty))) (.var .z)).fam γ).Functional := by
  rintro w g p g' q x y h h' hp hq
  simp only [Assn.fam, point, reserved, Set.mem_singleton_iff] at hp hq
  rw [val_wk', Ref.val_var_z] at hp hq
  subst p; subst q
  have eq := (of_join_single h).1.symm.trans (of_join_single h').1
  exact Function.LeftInverse.injective Reserved.decode_encode (Option.some.inj eq)

theorem known {l : Tm sig .pure Γ (.base .loc)} {v : Tm sig .pure Γ (.base .val)}
    {γ : (J).env Γ} {h g : Heap N} (hp : h ∈ ((point K C l v).star .top).sat γ)
    (hj : Join h g w) : w.val ((J).val l γ) = some (encode ((J).val v γ)) := by
  obtain ⟨p, _, rfl, _, j⟩ := hp
  exact Heap.join_val hj (Heap.join_val j (single_val_self _ _))

theorem readStep {l : N} {v : Val N} (h : w.val l = some (encode v)) :
    (J).M.step ⟨.inl SEOp.read, l⟩ w = some {Res.mk ∅ (v, w)} := by
  change (w.val l).map _ = _
  rw [h, Option.map_some, Reserved.decode_encode]
  rfl

theorem writeStep {l : N} (v : Val N) (h : l ∈ w.dom) :
    (J).M.step ⟨.inl SEOp.write, (l, v)⟩ w = some {Res.mk ∅ (PUnit.unit, w.set l (encode v))} := by
  change (mach N).step ⟨SEOp.write, (l, encode v)⟩ w = _
  rw [Std.step_write, ite_eq_left h]
  rfl

theorem freeStep {l : N} (h : l ∈ w.dom) :
    (J).M.step ⟨.inl SEOp.free, l⟩ w = some {Res.mk ∅ (PUnit.unit, w.erase l)} := by
  change (mach N).step ⟨SEOp.free, l⟩ w = _
  rw [Std.step_free, ite_eq_left h]
  rfl

theorem restore (a : N) (v : Val N) (h : a ∉ w.dom) :
    inhaleSet (ptF a v) w = {Res.mk ∅ (PUnit.unit, w.set a v)} := by
  have priv : supp (𝔸 := N) (PUnit.unit, Heap.single a v) \ supp (ptF a v) = ∅ := by
    rw [supp_prod, supp_punit, Finset.empty_union]
    exact Finset.sdiff_eq_empty_iff_subset.mpr (supp_single_subset a v)
  ext o
  constructor
  · rintro ⟨⟨⟩, _, _, rfl, j, _, rfl⟩
    rw [priv, (of_join_single j).2.2.1]
    rfl
  · rintro rfl
    exact ⟨.unit, _, _, rfl, Heap.join_single h v, by rw [priv]; simp, by rw [priv]⟩

variable (l : Tm sig .pure Γ (.base .loc)) (γ : (implementation N).model.env Γ)

theorem removeStep {v : Val N} (hw : w.val ((J).val l γ) = some (encode v)) :
    orFault (exhaleSet (((occupied K C l).wk (A := .unit)).fam γ) w) =
      some {Res.mk ∅ (PUnit.unit, w.erase ((J).val l γ))} := by
  rw [exhaleSet_eq (precise l γ) (join_erase_single hw) (e := PUnit.unit) ⟨v, rfl⟩ Heap.w1]
  exact orFault_singleton _

private theorem nonempty {α : Type} {S : Set α} (h : orFault S ≠ none) : S.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun e => h (by rw [orFault, ite_eq_left e])

theorem removable (h : ¬ (J).M.Faults ((J).exhale .unit ((occupied K C l).wk.fam γ)) w) :
    ∃ v, w.val ((J).val l γ) = some (encode v) := by
  obtain ⟨_, _, _, _, j, ⟨v, rfl⟩, _⟩ := nonempty (fun e => h (faults_op_iff.mpr e))
  exact ⟨v, (of_join_single j).1⟩

theorem observable (h : ¬ (J).M.Faults ((J).observe (.base .val)
    ((point K C l.wk (.var .z)).fam γ)) w) :
    ∃ v, w.val ((J).val l γ) = some (encode v) ∧
      orFault (observeSet ((point K C l.wk (.var .z)).fam γ) w) = some {Res.mk ∅ (v, w)} := by
  obtain ⟨_, v, _, p, j, hp, _⟩ := nonempty (fun e => h (faults_op_iff.mpr e))
  refine ⟨v, ?_, ?_⟩
  · simp only [Assn.fam, point, reserved, Set.mem_singleton_iff] at hp
    rw [val_wk', Ref.val_var_z] at hp
    subst p
    exact (of_join_single j).1
  · rw [observeSet_eq (functional l γ) j hp Heap.w1]
    exact orFault_singleton _

end Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs

module

public import Silmaril.SSA.MorphismCompleteness.Allocation
public import Silmaril.SSA.MorphismCompleteness.Interleaved
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-!
# A failure of C1 for every class containing the standard heap

New proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/guides/ssa-morphism-models.md` for the exact hypotheses.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.Allocation.Proofs

open _root_.SSA Ref Nom SepAlg Std AllocationFreshness
open AssertionCompleteness (realize)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Model N sig W} {Γ : Ctx sig}

/-- The first-order formula tests singleton target sets. -/
theorem remainder_iff (C : Cells I) (γ : I.env Γ) (x : I.ty Loc) (g : W) :
    g ∈ (remainder C).sat (γ, x) ↔ ∀ y, y ≠ x → targets C g y ≠ {x} := by
  have expand : g ∈ (remainder C).sat (γ, x) ↔
      ¬ ∃ y, y ≠ x ∧ x ∈ targets C g y ∧ ¬ ∃ z, z ∈ targets C g y ∧ z ≠ x := by
    simp only [remainder, refers, Assn.and, AssertionCompleteness.neg, Assn.eq, Assn.ex,
      Assn.pure, Assn.star, Assn.top, Assn.subst, minimal, Spec.postAt, Model.val,
      Model.var, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, targets]
  rw [expand]
  constructor
  · intro h y ne eq
    apply h
    refine ⟨y, ne, eq.symm ▸ Set.mem_singleton x, ?_⟩
    rintro ⟨z, hz, hn⟩
    exact hn (Set.mem_singleton_iff.mp (eq ▸ hz))
  · rintro h ⟨y, ne, hit, alone⟩
    apply h y ne
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hit)
    intro z hz
    by_contra hn
    exact alone ⟨z, hz, hn⟩

/-- An equivariant relation cannot single out a name outside the support
of all its parameters. Here those parameters are a location and a state. -/
theorem fresh_remainder (A : World) (γ : A.interp.model.env Γ)
    (x : A.interp.model.ty Loc) (g : A.interp.State)
    (h : Disjoint (supp (𝔸 := A.interp.Names) x) (supp g)) :
    g ∈ (remainder A.cells).sat (γ, x) := by
  apply (remainder_iff A.cells γ x g).mpr
  intro y ne eq
  have hit : x ∈ targets A.cells g y := eq.symm ▸ Set.mem_singleton x
  have sub : supp (𝔸 := A.interp.Names) x ⊆ supp y ∪ supp g := by
    apply supp_subset
    intro π hp
    have hy : π • y = y := smul_eq_of_fixes_supp (fun a ha => hp a (Finset.mem_union_left _ ha))
    have hg : π • g = g := smul_eq_of_fixes_supp (fun a ha => hp a (Finset.mem_union_right _ ha))
    have hz : π • x ∈ targets A.cells (π • g) (π • y) := by
      change π • g ∈ (A.cells.star .top).sat (((), A.interp.model.pop .ptr (π • x)), π • y)
      rw [A.interp.model.pop_smul]
      exact (A.cells.star .top).smul_mem π (((), A.interp.model.pop .ptr x), y) g hit
    rw [hy, hg, eq] at hz
    exact hz
  obtain ⟨b, hb⟩ := A.nonempty x
  exact (Finset.mem_union.mp (sub hb)).elim
    (Finset.disjoint_left.mp (A.apart x y (Ne.symm ne)) hb) (Finset.disjoint_left.mp h hb)

/-- A semantic strengthening for the validity proof only. -/
private def strong (C : Cells I) : Spec I .alloc where
  G := .unit
  pre := fun _ _ => Set.univ
  post := fun v _ x => (C.star (remainder C)).sat (((), v), x)
  pre_smul := fun _ _ _ _ _ => trivial
  post_smul := fun π v _ x w => (C.star (remainder C)).smul_mem π (((), v), x) w

private theorem strong_valid (A : World) : (strong A.cells).Valid True := by
  intro a b h _ g w hj
  obtain ⟨O, step, ne, good⟩ := A.alloc a b emp rfl w w (join_comm (join_emp w))
  refine ⟨O, step, ne, ?_⟩
  intro o ho
  obtain ⟨B, x, c, z, eq, avoid, add, cell, sub, fresh⟩ := good o ho
  obtain ⟨ch, own, frame⟩ := join_assoc' add hj
  rw [NomSepAlg.supp_emp, Finset.union_empty, A.w1 _ _ _ hj, ← Finset.union_assoc] at avoid
  have hx : Disjoint (supp (𝔸 := A.interp.Names) x) (supp h) :=
    avoid.mono (fresh trivial) (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  refine ⟨B, x, ch, z, eq, avoid, frame, ⟨c, h, cell, fresh_remainder A (Γ := [Value]) ((), a) x h hx, own⟩, ?_, fresh⟩
  rw [supp_prod, A.w1 _ _ _ own, ← Finset.union_assoc, ← supp_prod]
  rw [NomSepAlg.supp_emp, Finset.union_empty] at sub
  exact (Finset.union_subset_union sub (Finset.Subset.refl _)).trans
    (Finset.union_right_comm _ _ _).subset


/-- Universal framed validity. Pure constructors, actions, heaps and
points-to can vary. This uses only the displayed properties of `World`. -/
theorem valid (A : World) :
    EqReg (.arr Loc (post A.cells) .one) (realize A.interp.model (direct (Γ := Γ)))
      (realize A.interp.model indirect) .top := by
  let I := A.interp.model
  let L : LTyR I Γ (.arr Loc) := .arr Loc (post A.cells) .one
  let v : Tm sig .pure Γ Value := .pop (S := sig) (.num 0) .unit
  let sp := strong A.cells
  have jump : ValidReg .part L.wk (.app .stoup (.var .z))
      ((sp.postAt v .unit).star (Assn.emp (Γ := Γ)).wk) Fx.one := by
    apply (ValidReg.app (ValidLab.stoup .part L.wk) (.var .z)).conseq
    rintro ⟨γ, x⟩ w ⟨h, _, hh, rfl, hj⟩
    obtain rfl := join_func hj (join_emp h)
    obtain ⟨a, b, ha, hb, join⟩ := hh
    simp only [Assn.subst, Assn.map, Model.val, Model.var]
    exact ⟨a, b, ha, (remainder_iff A.cells γ x b).mpr ((remainder_iff ..).mp hb), join⟩
  have step := ValidReg.op A.equivariant A.noInvent A.w1 sp (strong_valid A)
    (ro := False) (det := False) False.elim False.elim v .unit jump
  have t : TypReg L (realize I direct) .top :=
    (step.conseq (fun _ w _ => ⟨w, emp, trivial, rfl, join_emp w⟩)).typ
  have same (γ : I.env Γ) : (realize I indirect).den γ = (realize I direct).den γ := by
    change Tree.bind _ (fun x => Tree.ret (I.val (Γ := Loc :: Γ) (.var .z) (γ, x))) = _
    simp only [Model.val, Model.var, Tree.bind_ret]
  refine ⟨validReg_none_iff.mpr t, validReg_none_iff.mpr ?_, ?_⟩
  · intro γ
    rw [same]
    exact t γ
  · intro γ h hh g w hj
    rw [same]

/-- The target relation specializes to ordinary heap lookup. -/
theorem standard_targets (w : Heap N) (y x : N) :
    x ∈ targets (standardCells N) w y ↔ w.val y = some (.name x) := by
  constructor
  · rintro ⟨_, _, rfl, _, join⟩
    exact Heap.join_val join (single_val_self _ _)
  · intro h
    exact ⟨_, _, rfl, trivial, join_comm (join_erase_single h)⟩

/-- At the standard heap the common assertion excludes every dangling
pointer to the new address. -/
theorem standard_post :
    (post (standardCells N) (Γ := Γ)).Entails unreferenced := by
  rintro ⟨γ, x⟩ w ⟨c, h, hc, avoid, join⟩
  have eq : c = Heap.single x (.num 0) := by
    simpa only [Spec.postAt, minimal, standardCells, Set.mem_singleton_iff, Model.val, model, pop] using hc
  clear hc
  subst c
  obtain ⟨new, _, _, rest⟩ := of_join_single (join_comm join)
  apply (unreferenced_iff γ x w).mpr
  intro hx
  obtain ⟨y, ref⟩ := Heap.mem_rng.mp hx
  have ne : y ≠ x := by rintro rfl; rw [new] at ref; cases ref
  have hit : h.val y = some (.name x) := by rw [rest, Heap.erase_val, ite_eq_right ne, ref]
  apply (remainder_iff _ γ x h).mp avoid y ne
  ext z
  rw [standard_targets, hit, Set.mem_singleton_iff]
  exact ⟨fun h => Val.name.inj (Option.some.inj h).symm, fun h => by rw [h]⟩

/-- Section 4.1 presupposes both typings at any grades. For a sound
table, this check on its entries implies the bound after *all* substitutions. -/
theorem typed_entries {G : Specs (model N)} {E : EffAlg (model N)}
    (hs : G.sp .alloc = allocSpec) (sound : ∀ {j}, Der G E j → j.Valid)
    (typed : ∀ {Γ l} (L : LTyR (model N) Γ l) r s P,
      G.ax L r s P → Typed G E L r P ∧ Typed G E L s P) : BoundedEntries G := by
  intro Γ Δ l L r s P h σ
  obtain ⟨a, b⟩ := typed L r s P h
  exact ⟨typing_bound_subst hs sound a.choose_spec σ, typing_bound_subst hs sound b.choose_spec σ⟩

/-- This equation is valid universally, yet fails at the standard proof
oracle even with interleaved (Ext) and sound, bounded table entries. -/
theorem not_provable {G : Specs (model N)} (E : EffAlg (model N))
    (hs : G.sp .alloc = allocSpec) (hv : ∀ f, (G.sp f).Valid (G.fresh f))
    (ha : ∀ {Γ l} (L : LTyR (model N) Γ l) r s P, G.ax L r s P → EqReg L r s P)
    (hb : BoundedEntries G) :
    ¬ WithExt G E (.eqReg (.arr Loc (post (standardCells N)) .one)
      (realize (model N) (direct (Γ := []))) (realize (model N) indirect) .top) := by
  intro d
  have b := (interleaved_bound hs hv ha hb d).1
  have h : Bounded (.arr Loc unreferenced .one) (realize (model N) (direct (Γ := []))) .top :=
    mono b (fun _ => Set.Subset.rfl) (fun γ x => standard_post (γ, x))
  exact not_uniform (Γ := []) () (direct_uniform h)

/-- Failure of the existing `Language.C1` with no restriction on the
model class beyond the properties of `World` and standard membership.
The derivation has the original specifications and semantic entailments. -/
theorem not_C1 (admitModel : World → Prop) (h : admitModel (standard N)) (E : EffAlg (model N)) :
    ¬ (language (fun i : {A // admitModel A} => i.val)).C1 ⟨standard N, h⟩ (specs N) E := by
  intro complete
  have d := complete (Γ := []) .allocated direct indirect () (fun i => valid i.val)
  exact not_provable (G := specs N) E rfl specs_valid
    (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim) (of_der d)

end Silmaril.SSA.MorphismCompleteness.Allocation.Proofs

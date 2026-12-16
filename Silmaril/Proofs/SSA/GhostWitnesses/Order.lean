module

public import Silmaril.SSA.GhostWitnesses.Order.Defs

/-! A variant of Neel Krishnaswami's exhale/exhale example, theory §5.3.
The location already occurs in a one-cell heap. Both orders have the
same exact empty-heap postcondition, in every frame. -/

public section

namespace SSA.GhostWitnesses.Order.Proofs

open Nom SepAlg Ref Machine SSA.Std
open scoped Pointwise

private noncomputable abbrev I := model ℕ
private noncomputable abbrev M := I.M
private theorem he : M.Equivariant := withGhost_equivariant equivariant
private theorem hi : M.NoInvent := withGhost_noInvent noInvent Heap.w1

private noncomputable abbrev F := witness.fam (PUnit.unit, 0)
private noncomputable abbrev pick := I.exhale loc F
private noncomputable abbrev erase (γ : I.env ctx) := I.exhale .unit (part.fam γ)
private noncomputable abbrev finish (γ : I.env ctx) (a : ℕ) :=
  (erase γ).bind fun _ => Tree.ret a

private theorem after_den (γ : I.env ctx) :
    after.den γ = (erase γ).bind (fun _ => pick) := by
  simp only [after, RTm.den, jump, Ref.Model.val]
  change (erase γ).bind (fun _ => pick.bind Tree.ret) = _
  rw [Tree.bind_ret]

private theorem rest_den (γ : I.env ctx) (a : ℕ) :
    (RTm.exhale .unit (part.ren Ren.wk.lift) (jump.ren Ren.swap)).den (γ, a) =
      finish γ a := by
  rw [RTm.den, fam_wk (B := loc) part γ a]
  apply congrArg (Tree.bind (erase γ))
  funext u
  rw [RTm.den_swap jump γ u a, jump, RTm.den_exit, Ref.Model.val]
  rfl

private theorem before_den (γ : I.env ctx) :
    before.den γ = pick.bind (finish γ) := by
  exact congrArg (Tree.bind pick) (funext (rest_den γ))

private theorem tail_supported (γ : I.env ctx) :
    FunSupports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) (finish γ) := by
  rw [← funext (rest_den γ)]
  exact funSupports_cont (A := loc) _ γ id (fun _ _ => rfl)

private theorem empty_family : supp (𝔸 := ℕ) F = ∅ := by
  have h : F = (Assn.emp (I := I) (Γ := [loc])).fam .unit := rfl
  rw [h]
  apply Finset.subset_empty.mp
  exact (supp_fam_subset _ _).trans (supp_subset (t := ∅) fun _ _ => rfl)

private theorem pick_out (w : Heap ℕ) : M.OutIs pick w (exhaleSet F w) := by
  apply outIs_op
  change orFault (exhaleSet F w) = _
  have hn : (exhaleSet F w).Nonempty := ⟨_, 0, w, emp, join_emp _, rfl, rfl⟩
  rw [orFault, ite_eq_right hn.ne_empty]
  rfl

variable {γ : (model ℕ).env ctx} {p g w : Heap ℕ}

private theorem remove_step (hp : p ∈ pre.sat γ) (j : Join p g w) :
    M.step (exhaleA .unit (part.fam γ)) w = some {Res.mk ∅ (PUnit.unit, g)} := by
  change orFault (exhaleSet (part.fam γ) w) = _
  have hd : (part.fam γ).Determinate := ptAnyF_determinate ((model ℕ).val (.var .z) γ)
  rw [exhaleSet_eq hd (e := .unit) (join_comm j) hp Heap.w1, orFault_singleton]
  rfl

private theorem after_out (hp : p ∈ pre.sat γ) (j : Join p g w) :
    M.OutIs (after.den γ) w (exhaleSet F g) := by
  rw [after_den]
  apply (pick_out g).of_out_eq
  exact out_op_bind_uniq he hi (fun π e _ => supports_exhale witness (.unit, 0) π e) (remove_step hp j)

private theorem finish_out (hp : p ∈ pre.sat γ) (j : Join p g w) (a : ℕ) :
    M.OutIs (finish γ a) w {Res.mk ∅ (a, g)} := by
  apply (outIs_ret (M := M) a g).of_out_eq
  have ha := supports_ret_val (I := I) (Γ := [loc]) (.var .z) (.unit, a)
  simp only [Ref.Model.val, Ref.Model.var] at ha
  exact out_op_bind_uniq he hi (fun π e _ => ha π e) (remove_step hp j)

private def keeps (p : Heap ℕ) : Set (ℕ × Heap ℕ) := {x | x.2 = p}

private theorem supported (p : Heap ℕ) :
    Supports (↑(supp (𝔸 := ℕ) p) : Set ℕ) (keeps p) := by
  intro π hf
  have fixed : π • p = p := smul_eq_of_fixes_supp hf
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change π⁻¹ • x.2 = p ↔ x.2 = p
  rw [inv_smul_eq_iff, fixed]

private theorem frame_pick {c : I.T ℕ} (o : M.OutIs c w (exhaleSet F g))
    {p' f : Heap ℕ} (j : Join p' f g) :
    ¬ M.Faults c w ∧ ∀ B x v, M.Exits c w B x v →
      ∃ B' y p'' v', Res.mk B (x, v) = Res.mk B' (y, v') ∧
        Disjoint B' (supp (𝔸 := ℕ) f) ∧ Avoids B' (keeps p') ∧ Join p'' f v' ∧ (y, p'') ∈ keeps p' := by
  refine ⟨o.1, fun B x v ex => ?_⟩
  obtain ⟨a, u, _, h, rfl, e⟩ := (o.2.2 _).mp ⟨B, x, v, ex, rfl⟩
  have eq : g = u := join_func h (join_emp u)
  subst u
  have dis : Disjoint (supp (𝔸 := ℕ) a \ (supp F ∪ supp g)) (supp g) :=
    Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ k)
  have incl := Heap.w1 _ _ _ j
  refine ⟨_, a, p', g, e, dis.mono_right ?_, ⟨_, supported p', dis.mono_right ?_⟩, j, rfl⟩
  · rw [incl]; exact Finset.subset_union_right
  · rw [incl]; exact Finset.subset_union_left

/-- Both orders consume exactly the owned part in every frame. -/
theorem endpoints : TypReg post after pre ∧ TypReg post before pre := by
  constructor
  · intro γ p hp g w j
    exact frame_pick (after_out hp j) (join_comm (join_emp g))
  · intro γ p hp g w j
    have a : M.Triple pick {p} (keeps p) := by
      rintro _ rfl f u h
      exact frame_pick (pick_out u) h
    have b : ∀ x, M.Triple (finish γ x) {u | (x, u) ∈ keeps p} (keeps emp) := by
      rintro x _ rfl f u h
      have k := finish_out hp h x
      refine ⟨k.1, fun B y v ex => ?_⟩
      have eq := (k.2.2 _).mp ⟨B, y, v, ex, rfl⟩
      exact ⟨∅, x, emp, f, eq, Finset.disjoint_empty_left _,
        ⟨_, supported _, Finset.disjoint_empty_left _⟩, join_comm (join_emp _), rfl⟩
    rw [before_den]
    exact Triple.bind he (supports_exhale witness (.unit, 0)) (supported p) (supported emp) a b p rfl g w j

/-- A free name from the original state can escape exactly in the
witness-first order. Taking the state away privatizes that name. -/
theorem not_exchange : ¬ AgreeReg after before pre := by
  let γ : I.env ctx := (.unit, 0)
  let w : Heap ℕ := Heap.single 0 (.name 1)
  have hp : w ∈ pre.sat γ := by
    refine ⟨.name 1, ?_⟩
    simp only [Ref.Model.val, Ref.Model.var]
    rfl
  let r := Res.mk (∅ : Finset ℕ) (1, (emp : Heap ℕ))
  have o : M.ExitsTo pick w (Res.mk ∅ (1, w)) := by
    apply ((pick_out w).2.2 _).mpr
    refine ⟨1, w, emp, join_emp _, rfl, ?_⟩
    rw [supp_name, empty_family, Finset.empty_union, show supp (𝔸 := ℕ) w = {0, 1} by
      dsimp only [w]
      rw [Heap.supp_single, Val.supp_name]]
    rfl
  have yes : M.ExitsTo (before.den γ) w r := by
    rw [before_den]
    have e := o.bind he hi (tail_supported γ) (Finset.disjoint_empty_left _)
      (((finish_out hp (join_emp _) 1).2.2 r).mpr rfl)
    rwa [Res.nu_empty] at e
  intro eq
  have k := after_out hp (join_emp w)
  have same := (out_eq_iff.mp (eq γ w hp emp w (join_emp w))).2 k.1
  have bad := exhaleSet_supp Heap.w1 ((k.2.2 r).mp ((same.1 r).mpr yes))
  rw [empty_family, NomSepAlg.supp_emp, Finset.union_empty] at bad
  have name : 1 ∈ supp (𝔸 := ℕ) r := by
    dsimp only [r]
    rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, supp_name]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  exact Finset.notMem_empty _ (bad name)

end SSA.GhostWitnesses.Order.Proofs

module

public import Silmaril.SSA.GhostWitnesses.Choice.Defs

/-! Neel Krishnaswami's theory §5.3. Counterexamples with both framed
endpoint triples on the standard heap. -/

public section

namespace SSA.GhostWitnesses.Choice.Proofs

open Nom SepAlg Ref Machine SSA.Std
open scoped Pointwise

private noncomputable abbrev I := model ℕ
private noncomputable abbrev M := I.M
private noncomputable abbrev F := family.fam .unit
private abbrev X : Type := PUnit ⊕ PUnit
private def out (c : Bool) (x : X) : X := if c then x else .inl .unit
private def answers (c : Bool) (w : Heap ℕ) := Set.range fun x : X => Res.mk (∅ : Finset ℕ) (out c x, w)
private noncomputable abbrev head (b : Bool) := if b then I.observe bit F else I.exhale bit F

private theorem fixed (x : X) : supp (𝔸 := ℕ) x = ∅ :=
  Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => by cases x <;> rfl)

private theorem first (b : Bool) (w : Heap ℕ) : M.OutIs (head b) w (answers true w) := by
  have h : exhaleSet F w = answers true w := by
    ext o
    constructor
    · rintro ⟨x, u, _, j, rfl, rfl⟩
      have e : w = u := join_func j (join_emp u)
      subst u
      rw [fixed, Finset.empty_sdiff]
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨x, w, emp, join_emp _, rfl, ?_⟩
      rw [fixed, Finset.empty_sdiff]
      rfl
  have h' : observeSet F w = exhaleSet F w := by
    ext o
    constructor <;> rintro ⟨x, u, _, j, rfl, e⟩ <;>
      have eq : w = u := join_func j (join_emp u) <;> subst u <;>
      exact ⟨x, w, emp, j, rfl, e⟩
  have hn : (answers true w).Nonempty := ⟨_, .inl .unit, rfl⟩
  cases b
  · apply outIs_op
    change orFault (exhaleSet F w) = _
    rw [h, orFault, ite_eq_right hn.ne_empty]
    rfl
  · apply outIs_op
    change orFault (observeSet F w) = _
    rw [h', h, orFault, ite_eq_right hn.ne_empty]
    rfl

private theorem den_tail (c : Bool) (x : X) : (tail c).den (.unit, x) = Tree.ret (out c x) := by
  cases c <;> simp only [tail, Bool.false_eq_true, ↓reduceIte, RTm.den_exit, Ref.Model.val] <;> rfl

private theorem both (b c : Bool) (w : Heap ℕ) :
    M.OutIs ((program b c).den .unit) w (answers c w) := by
  have body : (program b c).den .unit = (head b).bind fun x => (tail c).den (.unit, x) := by
    cases b <;> rfl
  rw [body]
  have hs : Supports (↑(supp (𝔸 := ℕ) PUnit.unit) : Set ℕ) (head b) := by
    cases b
    · exact supports_exhale family .unit
    · exact supports_observe family .unit
  have he : M.Equivariant := withGhost_equivariant equivariant
  have hi : M.NoInvent := withGhost_noInvent noInvent Heap.w1
  have ht := funSupports_cont (tail c) .unit id (fun _ _ => rfl)
  have h := OutIs.bind he hi hs ht (first b w) _ (Finset.Subset.refl _)
    (O' := fun _ x u => {Res.mk ∅ (out c x, u)})
    (fun _ x u _ _ => by rw [den_tail]; exact outIs_ret _ _)
  apply h.congr
  ext o
  constructor
  · rintro ⟨B, x, u, _, ex, _, rfl, rfl⟩
    obtain ⟨y, hy⟩ := ((first b w).2.2 _).mp ⟨B, x, u, ex, rfl⟩
    obtain ⟨eq, hd⟩ := Res.eq_of_mk_eq_mk_empty hy.symm
    have ew : u = w := congrArg Prod.snd eq
    subst u
    rw [supp_prod, fixed, Finset.empty_union] at hd
    refine ⟨x, (Res.nu_eq_of_disjoint ?_).symm⟩
    simpa only [Res.supp_mk, Finset.sdiff_empty, supp_prod, fixed, Finset.empty_union] using hd
  · rintro ⟨x, rfl⟩
    have e := ((first b w).2.2 _).mpr ⟨x, rfl⟩
    obtain ⟨B, y, u, ex, hy⟩ := e
    obtain ⟨eq, hd⟩ := Res.eq_of_mk_eq_mk_empty hy.symm
    have ew : u = w := congrArg Prod.snd eq
    have ey : y = x := congrArg Prod.fst eq
    subst u
    subst y
    rw [supp_prod, fixed, Finset.empty_union] at hd
    refine ⟨B, x, w, _, ex, ?_, rfl, ?_⟩
    · have hu : supp (𝔸 := ℕ) PUnit.unit = ∅ :=
        Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)
      rw [hu]; simp
    · apply Eq.symm
      apply Res.nu_eq_of_disjoint
      simpa only [Res.supp_mk, Finset.sdiff_empty, supp_prod, fixed, Finset.empty_union] using hd

private theorem typed {Γ : Ctx sig} {r : RTm I Γ (.arr bit) .reg} (P : Assn I Γ)
    (h : ∀ γ w, ¬ M.Faults (r.den γ) w ∧ ∀ o, M.ExitsTo (r.den γ) w o → o ∈ answers true w) :
    TypReg (.arr bit .top Fx.one) r P := by
  intro γ p _ g w j
  refine ⟨(h γ w).1, fun B x v ex => ?_⟩
  obtain ⟨y, e⟩ := (h γ w).2 _ ⟨B, x, v, ex, rfl⟩
  exact ⟨∅, y, p, w, e.symm, Finset.disjoint_empty_left _,
    ⟨∅, fun _ _ => Set.smul_set_univ, Finset.disjoint_empty_left _⟩, j, trivial⟩

/-- Either program is safe on every frame and returns with its heap unchanged. -/
theorem endpoints (b c : Bool) : TypReg post (program b c) pre := by
  apply typed
  rintro ⟨⟩ w
  have h := both b c w
  exact ⟨h.1, fun o e => by
    obtain ⟨x, hx⟩ := (h.2.2 o).mp e
    exact ⟨out c x, hx⟩⟩

private theorem jump (c : Bool) (P : Assn I [bit]) : TypReg post.wk (tail c) P := by
  apply typed
  rintro ⟨⟨⟩, x⟩ w
  rw [den_tail]
  have h := outIs_ret (M := M) (out c x) w
  exact ⟨h.1, fun o e => ⟨out c x, ((h.2.2 o).mp e).symm⟩⟩

/-- This includes both presuppositions of the congruence premises, at
any refinement of the heap when the selected witness is the left injection. -/
theorem premise (P : Assn (model ℕ) [bit]) :
    EqReg post.wk (tail true) (tail false) (P.and (Assn.eqTop zero)) := by
  rw [eqReg_iff]
  refine ⟨jump _ _, jump _ _, ?_⟩
  rintro ⟨⟨⟩, x⟩ p ⟨_, hx⟩ g w j
  change x = (model ℕ).val zero .unit at hx
  simp only [zero, Ref.Model.val] at hx
  subst x
  rw [den_tail, den_tail]
  rfl

private theorem separate {t u : I.T X}
    (h : M.OutIs t emp (answers true emp)) (g : M.OutIs u emp (answers false emp)) :
    M.out t emp ≠ M.out u emp := by
  intro e
  let o := Res.mk (∅ : Finset ℕ) ((Sum.inr PUnit.unit : X), (emp : Heap ℕ))
  have ex := (h.2.2 o).mpr ⟨.inr .unit, rfl⟩
  obtain ⟨x, eq⟩ := (g.2.2 o).mp (((out_eq_iff.mp e).2 h.1).1 o |>.mp ex)
  have bad : out false x = Sum.inr PUnit.unit := congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty eq).1
  cases bad

private theorem empty_mem : emp ∈ pre.sat .unit := ⟨emp, emp, rfl, rfl, join_emp _⟩

/-- Dropping the witness condition from either congruence gives a false equation. -/
theorem not_congr (b : Bool) : ¬ AgreeReg (program b true) (program b false) pre := by
  intro h
  exact separate (both b true emp) (both b false emp) (h .unit emp empty_mem emp emp (join_emp _))

/-- Replacing observe by the selected witness also fails. -/
theorem not_observe :
    TypReg post ((tail true).subst₁ zero) pre ∧
    ¬ AgreeReg (program true true) ((tail true).subst₁ zero) pre := by
  have he : ((tail true).subst₁ zero).den .unit = Tree.ret (Sum.inl PUnit.unit : X) := by
    rw [RTm.den_subst₁, den_tail]
    simp only [zero, Ref.Model.val]
    rfl
  constructor
  · apply typed
    rintro ⟨⟩ w
    rw [he]
    have h := outIs_ret (M := M) (Sum.inl PUnit.unit : X) w
    exact ⟨h.1, fun o e => ⟨.inl .unit, ((h.2.2 o).mp e).symm⟩⟩
  · intro h
    have e := h .unit emp empty_mem emp emp (join_emp _)
    rw [he] at e
    apply separate (both true true emp) _ e
    apply (outIs_ret _ _).congr
    ext o
    exact ⟨fun k => ⟨.inl .unit, k.symm⟩, fun ⟨_, k⟩ => k.symm⟩

end SSA.GhostWitnesses.Choice.Proofs

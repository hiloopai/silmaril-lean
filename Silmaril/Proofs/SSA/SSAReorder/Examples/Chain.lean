module

public import Silmaril.SSA.SSAReorder.Examples.Defs

/-! The comparisons reduce on original syntax, without reducing classical shrinking. -/

public section

namespace SSA.Ord.ReorderExamples.Proofs

variable {S : Sig}

private theorem swap_twice {A B : S.Ty} ⦃C : S.Ty⦄ (x : Var [A, B] C) :
    swap (swap x) = x := by
  rcases x with _ | (_ | x)
  · rfl
  · rfl
  · cases x

/-- The two parent functions disagree even after exchanging the labels. -/
theorem different_trees (A : S.Ty) :
    (nested A).iface.N ≠ (siblings A).iface.N ∧
      (nested A).par ≠ mapPar swap swap (siblings A).par := by
  constructor
  · intro e
    change [Ty.unit, .prod .unit .unit] = [.prod .unit .unit, .unit] at e
    cases e
  · intro e
    have h := congrFun e ⟨⟨.prod .unit .unit, .s .z⟩, trivial⟩
    cases h

private theorem chain_bnd (A : S.Ty) (n : (siblings A).iface.Node) :
    (siblings A).iface.bnd n = (nested A).iface.bnd (mapNode swap n) := by
  rcases n with _ | ⟨C, x⟩
  · rfl
  · change Var [.prod .unit .unit, .unit] C at x
    rcases x with _ | (_ | x)
    · rfl
    · rfl
    · cases x

private theorem chain_blocks (A : S.Ty) :
    (nested A).prog.SameBlocks (siblings A).prog swap (chain_bnd A) := by
  rintro (_ | ⟨C, x⟩)
  · rfl
  · change Var [.prod .unit .unit, .unit] C at x
    rcases x with _ | (_ | x)
    · refine Prog.namedAs_of_embed (nested A).prog (siblings A).prog swap (chain_bnd A)
        (some ⟨_, .z⟩) (some ⟨_, .s .z⟩) rfl (Ren.wk (Γ := [A, A]))
        (Ren.id [.prod .unit .unit, .unit, A]) ?_ ?_ ?_
      · intro D y
        change Var [A, A] D at y
        rcases y with _ | (_ | y) <;> rfl
      · intro D y
        change Var [.prod .unit .unit, .unit, A] D at y
        rcases y with _ | (_ | (_ | y)) <;> rfl
      · rfl
    · refine Prog.namedAs_of_embed (nested A).prog (siblings A).prog swap (chain_bnd A)
        (some ⟨_, .s .z⟩) (some ⟨_, .z⟩) rfl (Ren.id [A, A])
        (Ren.id [.prod .unit .unit, .unit, A]) ?_ ?_ ?_
      · intro D y
        change Var [A, A] D at y
        rcases y with _ | (_ | y) <;> rfl
      · intro D y
        change Var [.prod .unit .unit, .unit, A] D at y
        rcases y with _ | (_ | (_ | y)) <;> rfl
      · rfl
    · cases x

/-- Construct a reordering in which the block labels have exchanged positions. -/
theorem chain_reorders (A : S.Ty) :
    ∃ w : (nested A).blocks.Reorder (siblings A).blocks, w.f = swap ∧ w.g = swap := by
  exact (SRgn.sameBlocks_iff_reorder (nested A) (siblings A) swap swap swap_twice swap_twice
    (chain_bnd A)).mp (chain_blocks A)

theorem chain_eqv (A : S.Ty) : Rgn.Eqv (nested A).rgn (siblings A).rgn := by
  exact SRgn.eqv_of_sameBlocks (nested A) (siblings A) swap swap swap_twice swap_twice
    (chain_bnd A) (chain_blocks A)

private theorem unique_perm (f : Ren (S := S) [.prod .unit .unit, .unit] [.unit, .prod .unit .unit]) :
    f = swap := by
  funext A x
  rcases x with _ | (_ | x)
  · rcases f .z with _ | (_ | z)
    · rfl
    · cases z
  · rcases f (.s .z) with _ | y
    · rfl
    · cases y with | s z => cases z
  · cases x

private theorem not_same (A : S.Ty)
    (f : Ren (changed A).iface.N (nested A).iface.N)
    (hb : ∀ n, (changed A).iface.bnd n = (nested A).iface.bnd (mapNode f n))
    (h : (nested A).prog.SameBlocks (changed A).prog f hb) : False := by
  have he : f = swap := unique_perm f
  subst f
  obtain ⟨y, hy, he⟩ := h.fv_match (some ⟨.prod .unit .unit, .z⟩)
    (some ⟨.prod .unit .unit, .s .z⟩) rfl (.s .z : Var [.unit, A, A] A) rfl
  change Var [A, A] A at y
  rcases y with _ | (_ | y)
  · cases hy
  · cases he
  · cases y

/-- Changing the binder read by b precludes every typed reordering. -/
theorem changed_no_reorder (A : S.Ty) :
    ¬ Nonempty ((nested A).blocks.Reorder (changed A).blocks) := by
  rintro ⟨w⟩
  exact not_same A w.f w.bnd ((SRgn.sameBlocks_iff_reorder (nested A) (changed A)
    w.f w.g w.fg w.gf w.bnd).mpr ⟨w, rfl, rfl⟩)

private theorem siblings_eqv (A : S.Ty) : Rgn.Eqv (siblings A).rgn (changed A).rgn := by
  let a : Tm S .pure [A] A := .var .z
  refine (Rgn.let_beta a (siblingBody .z).rgn).trans
    ((Rgn.Eqv.of_eq ?_).trans (Rgn.let_beta a (siblingBody (.s .z)).rgn).symm)
  simp only [siblingBody, SRgn.rgn, Rgn.subst₁, Rgn.subst]
  congr 1
  funext B y
  rcases y with _ | (_ | y)
  · rfl
  · rfl
  · cases y

/-- The binder change still preserves inherited equality by pure let beta.
Thus `Eqv` does not imply a reordering. -/
theorem changed_eqv (A : S.Ty) : Rgn.Eqv (nested A).rgn (changed A).rgn := by
  exact (chain_eqv A).trans (siblings_eqv A)

open Example

private theorem ten_bnd (n : tenSiblings.iface.Node) :
    tenSiblings.iface.bnd n = tenNested.iface.bnd (mapNode swap n) := by
  rcases n with _ | ⟨C, x⟩
  · rfl
  · change Var [.unit, .unit] C at x
    rcases x with _ | (_ | x)
    · rfl
    · rfl
    · cases x

private theorem ten_blocks :
    tenNested.prog.SameBlocks tenSiblings.prog swap ten_bnd := by
  rintro (_ | ⟨C, x⟩)
  · rfl
  · change Var [.unit, .unit] C at x
    rcases x with _ | (_ | x)
    · refine Prog.namedAs_of_embed tenNested.prog tenSiblings.prog swap ten_bnd
        (some ⟨_, .z⟩) (some ⟨_, .s .z⟩) rfl (Ren.wk (Γ := [nat]))
        (Ren.id [.unit, .unit, nat]) ?_ ?_ ?_
      · intro D y
        change Var [nat] D at y
        rcases y with _ | y <;> rfl
      · intro D y
        change Var [.unit, .unit, nat] D at y
        rcases y with _ | (_ | (_ | y)) <;> rfl
      · rfl
    · refine Prog.namedAs_of_embed tenNested.prog tenSiblings.prog swap ten_bnd
        (some ⟨_, .s .z⟩) (some ⟨_, .z⟩) rfl (Ren.id [nat])
        (Ren.id [.unit, .unit, nat]) ?_ ?_ ?_
      · intro D y
        change Var [nat] D at y
        rcases y with _ | y <;> rfl
      · intro D y
        change Var [.unit, .unit, nat] D at y
        rcases y with _ | (_ | (_ | y)) <;> rfl
      · rfl
    · cases x

/-- The `ten`/`add` chain from §3.6 with `b` nested or beside `a`. -/
theorem ten_reorders :
    ∃ w : tenNested.blocks.Reorder tenSiblings.blocks, w.f = swap ∧ w.g = swap := by
  exact (SRgn.sameBlocks_iff_reorder tenNested tenSiblings swap swap swap_twice swap_twice
    ten_bnd).mp ten_blocks

theorem ten_different_trees : tenNested.par ≠ mapPar swap swap tenSiblings.par := by
  intro h
  have hb := congrFun h ⟨⟨.unit, .s .z⟩, trivial⟩
  cases hb

theorem ten_eqv : Rgn.Eqv tenNested.rgn tenSiblings.rgn := by
  exact SRgn.eqv_of_sameBlocks tenNested tenSiblings swap swap swap_twice swap_twice
    ten_bnd ten_blocks

end SSA.Ord.ReorderExamples.Proofs

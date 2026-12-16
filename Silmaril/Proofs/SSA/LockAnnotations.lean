module

public import Silmaril.SSA.LockAnnotations.Defs

/-! Identical erasures and different annotated pool observations.
Independent proofs of Neel Krishnaswami's example in §4.16. -/

public section
namespace SSA.LockAnnotations.Proofs

open Nom SepAlg Ref _root_.SSA.Std
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

theorem typed {Ax : CAx9BA (thrD16 A)} (μ : Mode) (side : Bool) :
    CDerOn9BA (specsD16 A) (eff9BA A) Ax (fun _ => CRuleD16.NoDet)
      (.reg μ target (program side) entry (Fx.both Fx.nbOnly Fx.one)) := by
  refine CDerOn9BA.conseq (by decide) μ
    (CDerOn9BA.newlock (by decide) μ (R := deposit side) (F := (deposit (!side)).assn)
      (fun _ _ => thr_preciseD16 _) (fun _ _ _ => thr_noHeldD16 _) ?_) ?_
  · unfold target
    refine Std.CDerOn9BA.exit (fun _ h => h) μ _ (Fx.le_refl _) ?_
    intro γ q h
    rw [ModelD16.val_lg]
    simp only [ModelD16.val, ModelD16.var, ModelD16.cenv]
    change q ∈ (branch false).sat (γ.1, γ.2) ∨ q ∈ (branch true).sat (γ.1, γ.2)
    cases side
    · exact Or.inl h
    · exact Or.inr h
  · apply entails_of_eqD16
    cases side
    · rfl
    · exact star_commD16 _ _

/-- The erased equation needs only reflexivity. -/
theorem erased : (program (A := A) false).er = (program (A := A) true).er := rfl

theorem valid (side : Bool) : CValidReg9BA target (program (A := A) side) entry := by
  exact CDerOn9BA.safe_any equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_ax9BA h hv hv') (typed (Ax := ax9BA A) .part side)

theorem contextual (rules : Bool → CRuleD16 → Prop) :
    CtxEqAt (specsD16 A) (eff9BA A) (ax9BA A) rules target entry
      (program false) (program true) := by
  exact CtxEqAt.of_er_eq equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_ax9BA h hv hv') (valid false) (valid true) erased

theorem different : ¬ PoolEqAt9BA (program (A := A) false) (program true) entry := by
  intro eq
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let γ : (modelD16 A).env inputs := (((PUnit.unit, a), b), Val.num 0)
  let x := Heap.single a (Val.num 0)
  let y := Heap.single b (Val.num 0)
  let w := Heap.union x y
  let r : Part A (Heap A) (Fml A) := (x, emp)
  let p : Part A (Heap A) (Fml A) := (y, emp)
  let q : LPart A (Heap A) (Fml A) := ((w, emp), .none)
  have hx : r ∈ (thrD16 A).sem ((deposit false).at γ) := by
    simp [deposit, BodyInD16.fml, BodyInD16.pt, Fml.sem, Body.sem, statePart,
      ModelD16.val, ModelD16.var, γ, r, x]
    rfl
  have hy : p ∈ (thrD16 A).sem ((deposit true).at γ) := by
    simp [deposit, BodyInD16.fml, BodyInD16.pt, Fml.sem, Body.sem, statePart,
      ModelD16.val, ModelD16.var, γ, p, y]
    rfl
  have hj : Join r p (w, emp) := ⟨⟨Finset.disjoint_singleton.mpr hab, rfl⟩, join_emp _⟩
  have hq : q ∈ entry.sat γ :=
    ⟨(r, .none), (p, .none), ⟨hx, rfl⟩, ⟨hy, rfl⟩, hj, join_emp _⟩
  have hs := (eq γ q hq (supp γ ∪ supp q.1) Finset.subset_union_left
    Finset.subset_union_right).1
  unfold program at hs
  rw [CTm9BA.den_newlock, CTm9BA.den_newlock] at hs
  have h := Table.formula_eq (thr_preciseD16 _) hx hj hs
  have hh := (Body.pt.inj (congrArg Fml.body h)).1
  apply hab
  simpa [ModelD16.val, ModelD16.var, γ] using hh

theorem no_equation :
    ¬ CDerOn9BA (specsD16 A) (eff9BA A) (ax9BA A) (fun _ => CRuleD16.NoDet)
      (.eqReg true target (program false) (program true) entry) := by
  intro h
  exact different (CEq9BA.poolEqAt_std (by simp [CRuleD16.NoDet])
    (by simp [CRuleD16.NoDet]) h).2.2

end SSA.LockAnnotations.Proofs

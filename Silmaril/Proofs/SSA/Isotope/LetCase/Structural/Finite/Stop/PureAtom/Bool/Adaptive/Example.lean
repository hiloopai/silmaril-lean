module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example.ExampleProofs

open LocallyNameless (AbortEquiv HasType Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open Native.Example (LeafOp)
open BoolProofs (let_expand case_lit tree_reflect replay_iff leaf_typed_map symbol_pure)

private abbrev S : Ty Unit := boolTy

/-- The body after both queries, with the first answer unused. -/
private abbrev body : Tm Empty LeafOp 4 :=
  .case (.bv 0) (.op .send (.bv 3))
    (.case (.op .test (.bv 3)) (.op .send (.bv 3)) (.op .send (.bv 5)))

/-- The fallback after a negative second answer: ask `test x`, send `y` or `a`. -/
private abbrev fallback : Tm Empty LeafOp 3 :=
  .case (.op .test (.bv 1)) (.op .send (.bv 1)) (.op .send (.bv 3))

/-- The body under both answers. -/
private abbrev body₂ : Tm Empty LeafOp 5 :=
  .case (.bv 0) (.op .send (.bv 4))
    (.case (.op .test (.bv 4)) (.op .send (.bv 4)) (.op .send (.bv 6)))

private theorem body₂_typed : HasType LeafOp Γ₀ ((threeAtoms.snoc S).snoc S) body₂ .unit :=
  .case .bv (.op (f := LeafOp.send) .bv)
    (.case (.op (f := LeafOp.test) .bv) (.op (f := LeafOp.send) .bv) (.op (f := LeafOp.send) .bv))

private theorem body_typed : HasType LeafOp Γ₀ (threeAtoms.snoc S) body .unit :=
  .case .bv (.op (f := LeafOp.send) .bv)
    (.case (.op (f := LeafOp.test) .bv) (.op (f := LeafOp.send) .bv) (.op (f := LeafOp.send) .bv))

private theorem fallback_typed : HasType LeafOp Γ₀ threeAtoms fallback .unit :=
  .case (.op (f := LeafOp.test) .bv) (.op (f := LeafOp.send) .bv) (.op (f := LeafOp.send) .bv)

private theorem test_typed (j : Fin 3) :
    HasType LeafOp Γ₀ threeAtoms (.op .test (.bv j)) S :=
  .op (f := LeafOp.test) (by fin_cases j <;> exact .bv)

private theorem test_pure (j : Fin 3) : LocallyNameless.Pure false (.op LeafOp.test (.bv j) :
    Tm Empty LeafOp 3) :=
  .op (f := LeafOp.test) rfl .bv

/-- After a fixed second query on atom `j`, the body is the tree on keys `j`
and `test x`. -/
private theorem second (j : Fin 3) :
    AbortEquiv false Γ₀ threeAtoms (.let₁ (.op .test (.bv j)) body)
      (.case (.op .test (.bv j)) (Tm.op LeafOp.send (.bv 1)).lift fallback.lift) .unit := by
  refine (let_expand (test_typed j) (test_pure j) body_typed).trans ?_
  have hx : HasType LeafOp Γ₀ threeAtoms (.op .send (.bv 1)) .unit := .op (f := LeafOp.send) .bv
  exact .case (Refinement.refl (test_typed j))
    (MixedProofs.abortEquiv_lift_at (.equiv (case_lit (pe := false) true hx fallback_typed)))
    (MixedProofs.abortEquiv_lift_at (.equiv (case_lit (pe := false) false hx fallback_typed)))

/-- The dependent argument specializes under each literal of the first answer. -/
private theorem arg_true :
    AbortEquiv false Γ₀ threeAtoms
      (.case (lit true) (Tm.bv 1 : Tm Empty LeafOp 3).lift (Tm.bv 0).lift)
      (.bv 1) (.base ()) :=
  .equiv (case_lit true .bv .bv)

private theorem arg_false :
    AbortEquiv false Γ₀ threeAtoms
      (.case (lit false) (Tm.bv 1 : Tm Empty LeafOp 3).lift (Tm.bv 0).lift)
      (.bv 0) (.base ()) :=
  .equiv (case_lit false .bv .bv)

/-- The adaptive program natively replays to the fixed-key cofactored tree. -/
public theorem adaptive_replay :
    AbortEquiv false Γ₀ threeAtoms adaptive (leafRaw ops args cofactored) .unit := by
  have hK : HasType LeafOp Γ₀ (threeAtoms.snoc S)
      (.let₁ (.op .test (.case (.bv 0) (.bv 3) (.bv 2))) body₂) .unit :=
    .let₁ (.op (f := LeafOp.test) (.case .bv .bv .bv)) body₂_typed
  refine (let_expand (test_typed 2) (test_pure 2) hK).trans ?_
  have left : AbortEquiv false Γ₀ threeAtoms
      (.let₁ (.op .test (.case (lit true) (Tm.bv 1 : Tm Empty LeafOp 3).lift (Tm.bv 0).lift)) body)
      (.case (.op .test (.bv 1)) (Tm.op LeafOp.send (.bv 1)).lift fallback.lift) .unit :=
    (Refinement.let₁ (Refinement.op arg_true) (Refinement.refl body_typed)).trans (second 1)
  have right : AbortEquiv false Γ₀ threeAtoms
      (.let₁ (.op .test (.case (lit false) (Tm.bv 1 : Tm Empty LeafOp 3).lift (Tm.bv 0).lift)) body)
      (.case (.op .test (.bv 0)) (Tm.op LeafOp.send (.bv 1)).lift fallback.lift) .unit :=
    (Refinement.let₁ (Refinement.op arg_false) (Refinement.refl body_typed)).trans (second 0)
  exact .case (Refinement.refl (test_typed 2)) (MixedProofs.abortEquiv_lift_at left)
    (MixedProofs.abortEquiv_lift_at right)

/-- On the left path the repeated key `test x` keeps its earlier answer. -/
public theorem shared_key :
    AbortEquiv false Γ₀ threeAtoms (leafRaw ops args cofactored) (leafRaw ops args merged)
      .unit := by
  refine tree_reflect (qs := queryTerm ops args)
    (fun i => (queryDerivation ops (fun _ => rfl) args i).toHasType)
    (fun i => .op (show IsPure (false : Bool) (ops i) from rfl) (symbol_pure (args i)))
    (leaf_typed_map cofactored) (leaf_typed_map merged) (fun σ => ?_)
  simp only [cofactored, merged, QTree.map, QTree.select]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;>
    exact Refinement.refl (NativeLeaf.derivation _).toHasType

public theorem threeAtoms_atomic : Atomic threeAtoms := fun i => ⟨(), by fin_cases i <;> rfl⟩

private theorem key_code (i : Fin 3) :
    encode ((Free.ofSymbol (Φ := LeafOp) (pe := false) (args i)).eval (codeEnv threeAtoms_atomic)) =
      (Code.input (Fin.rev i).val : Code LeafOp) :=
  PureAtomProofs.codeEnv_var threeAtoms_atomic (Fin.rev i) (a := ()) (by fin_cases i <;> rfl)

/-- The three keys are distinct. -/
public theorem keys_injective : Function.Injective fun i : Fin 3 =>
    (ops i, encode ((Free.ofSymbol (Φ := LeafOp) (pe := false) (args i)).eval
      (codeEnv threeAtoms_atomic))) := by
  intro i j h
  have codes := congrArg Prod.snd h
  simp only [key_code] at codes
  exact Fin.rev_injective (Fin.ext (Code.input.inj codes))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example.ExampleProofs

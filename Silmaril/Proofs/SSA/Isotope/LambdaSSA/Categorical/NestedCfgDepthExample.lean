module

import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.NestedCfg.Admission.Finite.MultiNested.Depth.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.NestedCfg.Trim.Check.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Typing.Thms
import Mathlib.Tactic.FinCases

/-! # A right-selected inner row opens a sparse second-level loop -/

namespace Silmaril.Isotope.LambdaSSA.Semantics.Categorical.NestedCfgDepthExample

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open NestedAdmission.Finite.MultiNested (InnerMask)
open NestedAdmission.Finite.MultiNested.Depth

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private inductive Op where
  | poll
  | resume

private abbrev U : Ty Empty := .unit
private abbrev Pair : Ty Empty := .product U U
private abbrev exits : LCtx (Ty Empty) := [U, Pair]

instance : HasTy Op (Ty Empty) where
  src
    | .poll => U
    | .resume => Pair
  trg
    | .poll => .coprod Pair U
    | .resume => .coprod U Pair

private def keep : Fin 2 ↪ Fin 3 :=
  ⟨fun i => ⟨2 * i.val, by omega⟩, by
    intro i j h
    have eq := congrArg Fin.val h
    apply Fin.ext
    change 2 * i.val = 2 * j.val at eq
    omega⟩

private def deepMask : InnerMask := ⟨1, 2, keep, Fin.cases U (fun _ => Pair)⟩
private def outerMask : InnerMask := ⟨1, 1, Function.Embedding.refl _, Fin.cases U (fun _ => Pair)⟩

private def shape : Shape 3 :=
  .table outerMask (Fin.cases
    (.selected .inl (.table (.singleton U) (fun _ => .selected .inr (.table deepMask (fun _ => .ordinary)))))
    (fun _ => .ordinary))

/-- Deep written labels are local 0–2, enclosing 3, outer 4–5, and exits 6–7.
The branch to exit zero uses the payload captured two selected rows up. -/
private def deepRows (wrong : Bool) : Fin 3 → Region Op :=
  Fin.cases (.case (.op .poll (.var 0)) (.br (if wrong then 1 else 2) (.var 0)) (.br 6 (.var 3)))
    (Fin.cases (.br 6 .unit) (fun _ =>
      .case (.op .resume (.var 0)) (.br 0 (.var 0)) (.br 5 (.var 0))))

private def deep (wrong : Bool) : Region Op :=
  .cfg (.br 0 (.var 0)) 3 (deepRows wrong)

private def guard (tag : CaseTag) (exit : Nat) (body : Region Op) : Region Op :=
  let arm := body.renameVars (Silmaril.DeBruijn.lift Nat.succ)
  match tag with
  | .inl => .case (.var 0) arm (.br exit .unit)
  | .inr => .case (.var 0) (.br exit .unit) arm

private def middle (wrong : Bool) : Region Op :=
  .cfg (.br 0 (.inr (.var 0))) 1 (fun _ => guard .inr 3 (deep wrong))

private def outerRows (wrong : Bool) : Fin 2 → Region Op :=
  Fin.cases (guard .inl 2 (middle wrong)) (fun _ => .br 3 (.var 0))

private def graph (wrong : Bool) : Region Op :=
  .cfg (.br 0 (.inl .unit)) 2 (outerRows wrong)

private def outerTypes (other : Ty Empty) : Fin 2 → Ty Empty :=
  Fin.cases (.coprod U other) (fun _ => Pair)

private def deepTypes (dead : Ty Empty) : Fin 3 → Ty Empty := Fin.cases U (Fin.cases dead (fun _ => Pair))

private theorem guard_typed {Γ : VCtx (Ty Empty)} {L : LCtx (Ty Empty)} {A D : Ty Empty}
    {body : Region Op} {exit : Nat} (tag : CaseTag) (hit : At L exit U) (h : body.HasType (A :: Γ) L) :
    (guard tag exit body).HasType (tag.sumType A D :: Γ) L := by
  cases tag
  · exact .case (.var rfl) (h.renameVars ((Ren.wk Γ (.coprod A D)).lift A)) (.br hit .unit)
  · exact .case (.var rfl) (.br hit .unit) (h.renameVars ((Ren.wk Γ (.coprod D A)).lift A))

private theorem typed (wrong : Bool) (outerOther innerOther dead : Ty Empty)
    (badType : wrong = true → dead = Pair) : (graph wrong).HasType [] exits := by
  let outerLabels := List.ofFn (outerTypes outerOther) ++ exits
  let innerTypes : Fin 1 → Ty Empty := fun _ => .coprod innerOther U
  let innerLabels := List.ofFn innerTypes ++ outerLabels
  let deepLabels := List.ofFn (deepTypes dead) ++ innerLabels
  have row0 : (deepRows wrong 0).HasType [U, U, U] deepLabels := by
    cases wrong
    · exact .case (.op (.var rfl)) (.br rfl (.var rfl)) (.br rfl (.var rfl))
    · have eq := badType rfl
      subst dead
      exact .case (.op (.var rfl)) (.br rfl (.var rfl)) (.br rfl (.var rfl))
  have row1 : (deepRows wrong 1).HasType [dead, U, U] deepLabels := .br rfl .unit
  have row2 : (deepRows wrong 2).HasType [Pair, U, U] deepLabels :=
    .case (.op (.var rfl)) (.br rfl (.var rfl)) (.br rfl (.var rfl))
  have deepTyped : (deep wrong).HasType [U, U] innerLabels :=
    .cfg (deepTypes dead) (.br rfl (.var rfl)) (Fin.cases row0 (Fin.cases row1 (fun _ => row2)))
  have middleTyped : (middle wrong).HasType [U] outerLabels :=
    .cfg innerTypes (.br rfl (.inr (.var rfl))) (fun _ => guard_typed .inr rfl deepTyped)
  exact .cfg (outerTypes outerOther) (.br rfl (.inl .unit))
    (Fin.cases (guard_typed .inl rfl middleTyped) (fun _ => .br rfl (.var rfl)))

/-- The outward route has the compact coordinate 2 + 1 + 1 = 4 at the
deepest level and anchors the retained ordinary outer row at position 1. -/
example : compare? shape (graph false) [] exits = .certified := by decide

example : (graph true).HasType [] exits ∧
    CfgRestriction.check? keep 5 (deep true) = none ∧ compare? shape (graph true) [] exits = .unknown :=
  ⟨typed true U Pair Pair (fun _ => rfl), rfl, by decide⟩

private def replies (stop : Bool) : Op → Value Empty → Nat → Value Empty → Nat → Prop
  | .poll, .unit, 0, .inl (.pair .unit .unit), 1 => True
  | .resume, .pair .unit .unit, 1, .inl .unit, 2 => True
  | .poll, .unit, 2, .inr .unit, 3 => stop = true
  | .poll, .unit, 2, .inl (.pair .unit .unit), 3 => stop = false
  | .resume, .pair .unit .unit, 3, .inr (.pair .unit .unit), 4 => True
  | _, _, _, _, _ => False

private def env : Nat → Value Empty := fun _ => .unit

/-- The loop takes its local backedge, then both nesting boundaries route
the captured payload directly to the first actual exit. -/
example : Semantics.Region.Eval (replies true) env (graph false) 0 0 .unit 3 := by
  refine .cfg (.br (.inl .unit)) ?_
  refine .step (label := 0) (next := 2) (middle := .unit) (s₁ := 3) (by decide) ?_ (.exit (by decide))
  refine .case_inl .var (.cfg (.br (.inr .var)) ?_)
  refine .step (label := 0) (next := 3) (middle := .unit) (s₁ := 3) (by decide) ?_ (.exit (by decide))
  refine .case_inr .var (.cfg (.br .var) ?_)
  refine .step (label := 0) (next := 2) (middle := .pair .unit .unit) (s₁ := 1) (by decide) ?_ ?_
  · exact .case_inl (.op .var
      (show replies _ Op.poll .unit 0 (.inl (.pair .unit .unit)) 1 from True.intro)) (.br .var)
  refine .step (label := 2) (next := 0) (middle := .unit) (s₁ := 2) (by decide) ?_ ?_
  · exact .case_inl (.op .var
      (show replies _ Op.resume (.pair .unit .unit) 1 (.inl .unit) 2 from True.intro)) (.br .var)
  exact .step (label := 0) (next := 6) (by decide)
    (.case_inr (.op .var (show replies true Op.poll .unit 2 (.inr .unit) 3 from rfl)) (.br .var))
    (.exit (by decide))

/-- A different reply after the backedge crosses both boundaries into the
ordinary outer row, which returns through actual exit ordinal one. -/
example : Semantics.Region.Eval (replies false) env (graph false) 0 1 (.pair .unit .unit) 4 := by
  refine .cfg (.br (.inl .unit)) ?_
  refine .step (label := 0) (next := 1) (middle := .pair .unit .unit) (s₁ := 4) (by decide) ?_ ?_
  · refine .case_inl .var (.cfg (.br (.inr .var)) ?_)
    refine .step (label := 0) (next := 2) (middle := .pair .unit .unit) (s₁ := 4) (by decide) ?_ (.exit (by decide))
    refine .case_inr .var (.cfg (.br .var) ?_)
    refine .step (label := 0) (next := 2) (middle := .pair .unit .unit) (s₁ := 1) (by decide) ?_ ?_
    · exact .case_inl (.op .var
      (show replies _ Op.poll .unit 0 (.inl (.pair .unit .unit)) 1 from True.intro)) (.br .var)
    refine .step (label := 2) (next := 0) (middle := .unit) (s₁ := 2) (by decide) ?_ ?_
    · exact .case_inl (.op .var
      (show replies _ Op.resume (.pair .unit .unit) 1 (.inl .unit) 2 from True.intro)) (.br .var)
    refine .step (label := 0) (next := 2) (middle := .pair .unit .unit) (s₁ := 3) (by decide)
      (.case_inl (.op .var (show replies false Op.poll .unit 2 (.inl (.pair .unit .unit)) 3 from rfl)) (.br .var)) ?_
    exact .step (label := 2) (next := 5) (by decide)
      (.case_inr (.op .var (show replies false Op.resume (.pair .unit .unit) 3 (.inr (.pair .unit .unit)) 4
        from True.intro)) (.br .var)) (.exit (by decide))
  · exact .step (label := 1) (next := 3) (by decide) (.br .var) (.exit (by decide))

/-- The rejected edge really reaches the omitted middle slot of the
deepest table on the first reply. -/
example : Semantics.Region.Eval (replies true) env (graph true) 0 0 .unit 1 := by
  refine .cfg (.br (.inl .unit)) ?_
  refine .step (label := 0) (next := 2) (middle := .unit) (s₁ := 1) (by decide) ?_ (.exit (by decide))
  refine .case_inl .var (.cfg (.br (.inr .var)) ?_)
  refine .step (label := 0) (next := 3) (middle := .unit) (s₁ := 1) (by decide) ?_ (.exit (by decide))
  refine .case_inr .var (.cfg (.br .var) ?_)
  refine .step (label := 0) (next := 1) (middle := .pair .unit .unit) (s₁ := 1) (by decide)
    (.case_inl (.op .var (show replies true Op.poll .unit 0 (.inl (.pair .unit .unit)) 1 from True.intro))
      (.br .var)) ?_
  exact .step (label := 1) (next := 6) (by decide) (.br .unit) (.exit (by decide))

section Model

variable {V C : Type} [Category V] [Category C]
  [CartesianMonoidalCategory V] [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C] [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel (Ty Empty) V) [InstructionModel J M Op]

/-- The original typings independently choose both unselected summands
and the omitted deep local type. Every exact witness at those typings agrees. -/
example (roll : IterationRolling C) :
    ∃ f g : J.obj (ctxObj M []) ⟶ J.obj (labelObj M exits),
      RegionDenotes J M (typed false U Pair U (by intro h; cases h)) f ∧
      RegionDenotes J M (typed false .empty U Pair (by intro h; cases h)) g ∧ f = g := by
  obtain ⟨f, left⟩ := regionDenotes_exists J M (typed false U Pair U (by intro h; cases h))
  obtain ⟨g, right⟩ := regionDenotes_exists J M (typed false .empty U Pair (by intro h; cases h))
  exact ⟨f, g, left, right, compare?_sound J M shape roll (by decide) left right⟩

end Model

end Silmaril.Isotope.LambdaSSA.Semantics.Categorical.NestedCfgDepthExample

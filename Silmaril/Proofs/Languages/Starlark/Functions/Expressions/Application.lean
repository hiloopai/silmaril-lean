module

public import Silmaril.Languages.Starlark.Functions.Builtins.Thms
public import Silmaril.Languages.Starlark.Functions.Expressions.Denotation.Defs
public import Silmaril.Languages.Starlark.Functions.Expressions.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Key.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Expressions

open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Lowering
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (Flow cursorCollects_iff_collect)

private theorem expandStar_eq {state : State} {star : Option Value} {out : Outcome (List Value)}
    (ran : ExpandsStar state star out) : expandStar star state = out := by
  cases ran with
  | dict address =>
    cases read : dictEntries address state <;>
      simp [expandStar, Functor.map, EStateM.map, Outcome.resume, read] <;> rfl
  | range yields | stringElems yields | stringElemOrds yields =>
    exact congrArg (fun values => EStateM.Result.ok values state) ((cursorCollects_iff_collect _ _).mp yields)
  | @invalid value unsupported => cases value <;> simp_all [Builtins.IsCollection] <;> rfl
  | _ => rfl

private theorem expandsStar_denote (state : State) (star : Option Value) :
    ExpandsStar state star (expandStar star state) := by
  cases star with
  | none => exact .empty
  | some value =>
    cases value with
    | list address => exact .list address
    | tuple address => exact .tuple address
    | dict address => exact (expandStar_eq (.dict address)).symm ▸ .dict address
    | range => exact .range ((cursorCollects_iff_collect _ _).mpr rfl)
    | stringElems => exact .stringElems ((cursorCollects_iff_collect _ _).mpr rfl)
    | stringElemOrds => exact .stringElemOrds ((cursorCollects_iff_collect _ _).mpr rfl)
    | _ => exact .invalid (by simp [Builtins.IsCollection])

theorem expandsStar_iff_expandStar (state : State) (star : Option Value) (out : Outcome (List Value)) :
    ExpandsStar state star out ↔ expandStar star state = out :=
  ⟨expandStar_eq, fun equal => equal ▸ expandsStar_denote state star⟩

theorem expands_eq {state : State} {args : EvaluatedArguments} {out : Outcome Actual}
    (h : Expands args state out) : args.expand state = out := by
  cases h with
  | mappingError mapping =>
    simp [EvaluatedArguments.expand, mapping, bind, EStateM.bind]
  | spreadError mapping spread | success mapping spread =>
    simp [EvaluatedArguments.expand, mapping, expandStar_eq spread, bind, EStateM.bind, pure, EStateM.pure]

private theorem expands_denote (state : State) (args : EvaluatedArguments) :
    Expands args state (args.expand state) := by
  unfold EvaluatedArguments.expand
  simp only [bind, EStateM.bind, pure, EStateM.pure]
  cases mapping : expandStarStar args.starStar state with
  | error error next => exact .mappingError mapping
  | ok keys next =>
    dsimp only
    cases spread : expandStar args.star next with
    | error error final => exact .spreadError mapping (spread ▸ expandsStar_denote next args.star)
    | ok values final => exact .success mapping (spread ▸ expandsStar_denote next args.star)

private theorem dispatch_eq {program : Program} {available : List DeclarationId} {state : State}
    {callee : Value} {actual : Actual} {out : Outcome Value}
    {calls : ClosureRuns available} {bodyMeaning : ClosureMeaning available}
    {runs : State → Builtin → Actual → Outcome Value → Prop} {invoke : Builtin → Actual → Meaning Value}
    (closureEq : ∀ plan state out, calls plan state out → bodyMeaning plan state = out)
    (builtinEq : ∀ s id args o, runs s id args o → invoke id args s = o)
    (h : DispatchesUsing program available calls runs state callee actual out) :
    denoteDispatchUsing program available bodyMeaning invoke callee actual state = out := by
  cases h with
  | reject prepared => simp only [denoteDispatchUsing, prepared]
  | builtin prepared ran => simp only [denoteDispatchUsing, prepared, builtinEq _ _ _ _ ran]
  | returned prepared ran => simp only [denoteDispatchUsing, prepared, closureEq _ _ _ ran]
  | failed prepared ran => simp only [denoteDispatchUsing, prepared, closureEq _ _ _ ran]

private theorem dispatch_denote (program : Program) (available : List DeclarationId)
    (calls : ClosureRuns available) (bodyMeaning : ClosureMeaning available)
    {runs : State → Builtin → Actual → Outcome Value → Prop} {invoke : Builtin → Actual → Meaning Value}
    (closureComplete : ∀ plan state, calls plan state (bodyMeaning plan state))
    (builtinComplete : ∀ s id args, runs s id args (invoke id args s))
    (state : State) (callee : Value) (actual : Actual) :
    DispatchesUsing program available calls runs state callee actual
      (denoteDispatchUsing program available bodyMeaning invoke callee actual state) := by
  unfold denoteDispatchUsing
  cases prepared : prepareExpanded program available actual callee state with
  | error error next => exact .reject prepared
  | ok plan next =>
    cases plan with
    | builtin id bound => exact .builtin prepared (builtinComplete next id bound)
    | closure plan =>
      dsimp only
      have ran := closureComplete plan next
      cases body : bodyMeaning plan next with
      | ok flow final => exact .returned prepared (body ▸ ran)
      | error error final => exact .failed prepared (body ▸ ran)

variable {program : Program} {available : List DeclarationId}
  {calls : ClosureRuns available} {bodyMeaning : ClosureMeaning available}
  {key item : Value} {state : State} {out : Outcome Value}

theorem primitive_eq {program : Program} {s : State} {id : Builtin} {args : Actual} {out : Outcome Value}
    (ran : InvokesPrimitive program s id args out) : Builtins.CallableRender.invoke program id args s = out := by
  cases ran with
  | legacy h ran => simpa only [Builtins.CallableRender.invoke, h] using (Builtins.invokes_iff_invoke ..).mp ran
  | render h computed => simp only [Builtins.CallableRender.invoke, h, computed]

theorem primitive_denote (program : Program) (s : State) (id : Builtin) (args : Actual) :
    InvokesPrimitive program s id args (Builtins.CallableRender.invoke program id args s) := by
  unfold Builtins.CallableRender.invoke
  cases h : Builtins.CallableRender.selected s id args with
  | none => exact .legacy h ((Builtins.invokes_iff_invoke ..).mpr rfl)
  | some request => obtain ⟨kind, value⟩ := request; exact .render h rfl

private theorem unary_sound (closureEq : ∀ (p : Prepared available) s out, calls p s out → bodyMeaning p s = out)
    (h : CallsUnary program available calls key item state out) :
    denoteUnary program available bodyMeaning key item state = out :=
  dispatch_eq closureEq (fun _ _ _ _ => primitive_eq) h

private theorem unary_complete (closureComplete : ∀ (p : Prepared available) s, calls p s (bodyMeaning p s)) :
    CallsUnary program available calls key item state (denoteUnary program available bodyMeaning key item state) :=
  dispatch_denote program available calls bodyMeaning closureComplete
    (primitive_denote program) state key ⟨[item], []⟩

private theorem nullary_sound (closureEq : ∀ (p : Prepared available) s out, calls p s out → bodyMeaning p s = out)
    (h : CallsNullary program available calls key state out) :
    denoteNullary program available bodyMeaning key state = out :=
  dispatch_eq closureEq (fun _ _ _ _ => primitive_eq) h

private theorem nullary_complete (closureComplete : ∀ (p : Prepared available) s, calls p s (bodyMeaning p s)) :
    CallsNullary program available calls key state (denoteNullary program available bodyMeaning key state) :=
  dispatch_denote program available calls bodyMeaning closureComplete
    (primitive_denote program) state key ⟨[], []⟩

theorem builtin_eq {program : Program} {available : List DeclarationId}
    {calls : ClosureRuns available} {bodyMeaning : ClosureMeaning available}
    (closureEq : ∀ plan state out, calls plan state out → bodyMeaning plan state = out)
    {s : State} {id : Builtin} {args : Actual} {out : Outcome Value}
    (ran : InvokesWith program available calls s id args out) : denoteBuiltinWith program available bodyMeaning id args s = out := by
  cases ran with
  | catchCall idEq h =>
    subst id
    exact Builtins.Catch.runWith_eq_of_runsWith (callback := denoteNullary program available bodyMeaning)
      (fun _ _ _ ran => nullary_sound closureEq ran) h
  | primitive notCatch sort extremum h =>
    simp only [denoteBuiltinWith, ite_eq_right notCatch, sort, extremum, primitive_eq h]
  | @extremum kind input key out parsed noSort h =>
    have notCatch : id ≠ .host .catchError := fun he => by subst id; cases parsed
    simp only [denoteBuiltinWith, ite_eq_right notCatch, noSort, parsed]
    let unary := denoteUnary program available bodyMeaning key
    exact (Builtins.extremizes_iff (key := unary) (fun _ _ _ => Iff.rfl) input s out).mp
      (Builtins.extremizes_mono (fun _ _ _ ran => unary_sound closureEq ran) h)
  | @keyed source key reverse out keyed h =>
    have notCatch : id ≠ .host .catchError := fun he => by subst id; cases keyed
    simp only [denoteBuiltinWith, ite_eq_right notCatch, keyed]
    let unary := denoteUnary program available bodyMeaning key
    exact (Builtins.sortsKeyAt_iff (callback := unary) (fun _ _ _ => Iff.rfl) source reverse s out).mp
      (Builtins.sortsKeyAt_mono (fun _ _ _ ran => unary_sound closureEq ran) h)

theorem builtin_denote {program : Program} {available : List DeclarationId}
    {calls : ClosureRuns available} {bodyMeaning : ClosureMeaning available}
    (closureComplete : ∀ plan state, calls plan state (bodyMeaning plan state))
    (s : State) (id : Builtin) (args : Actual) :
    InvokesWith program available calls s id args (denoteBuiltinWith program available bodyMeaning id args s) := by
  unfold denoteBuiltinWith
  split
  · rename_i idEq
    exact .catchCall idEq (Builtins.Catch.runsWith_of_runWith (fun _ _ => nullary_complete closureComplete) args s)
  rename_i notCatch
  cases h : Builtins.keyedSortArgs id args with
  | none =>
    cases e : Builtins.keyedExtremumArgs id args with
    | none => exact .primitive notCatch h e (primitive_denote program s id args)
    | some parsed =>
      obtain ⟨kind, input, key⟩ := parsed
      refine .extremum e h ?_
      let unary := denoteUnary program available bodyMeaning key
      exact Builtins.extremizes_mono (fun _ _ _ eq => eq ▸ unary_complete closureComplete)
        ((Builtins.extremizes_iff (kind := kind) (key := unary) (fun _ _ _ => Iff.rfl) input s _).mpr rfl)
  | some parsed =>
    obtain ⟨source, key, reverse⟩ := parsed
    refine .keyed h ?_
    let unary := denoteUnary program available bodyMeaning key
    exact Builtins.sortsKeyAt_mono (fun _ _ _ eq => eq ▸ unary_complete closureComplete)
      ((Builtins.sortsKeyAt_iff (callback := unary) (fun _ _ _ => Iff.rfl) source reverse s _).mpr rfl)

theorem application_eq {program : Program} {available : List DeclarationId} {shape : ArgumentShape}
    {state : State} {values : List Value} {out : Outcome Value}
    {calls : ClosureRuns available} {bodyMeaning : ClosureMeaning available}
    (closureEq : ∀ plan state out, calls plan state out → bodyMeaning plan state = out)
    (h : AppliesWith program available calls shape state values out) :
    denoteApplicationWith program available bodyMeaning shape values state = out := by
  cases h with
  | expansionError expanded => simp only [denoteApplicationWith, bind, EStateM.bind, expands_eq expanded]
  | expanded expanded ran =>
    simp only [denoteApplicationWith, bind, EStateM.bind, expands_eq expanded, denoteDispatchWith]
    exact dispatch_eq closureEq (fun _ _ _ _ h => builtin_eq closureEq h) ran

theorem application_denote (program : Program) (available : List DeclarationId) (shape : ArgumentShape)
    (calls : ClosureRuns available) (bodyMeaning : ClosureMeaning available)
    (closureComplete : ∀ plan state, calls plan state (bodyMeaning plan state))
    (state : State) (callee : Value) (operands : List Value) :
    AppliesWith program available calls shape state (callee :: operands)
      (denoteApplicationWith program available bodyMeaning shape (callee :: operands) state) := by
  simp only [denoteApplicationWith, bind, EStateM.bind]
  have expanded := expands_denote state (shape.collect operands)
  cases expansion : (shape.collect operands).expand state with
  | error error next => exact .expansionError (expansion ▸ expanded)
  | ok actual next =>
    exact .expanded (expansion ▸ expanded)
      (dispatch_denote program available calls bodyMeaning closureComplete (builtin_denote closureComplete) next callee actual)

end Silmaril.Proofs.Languages.Starlark.Functions.Expressions

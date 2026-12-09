module

public import Silmaril.Languages.Starlark.Lists.Operational.Defs
import Silmaril.Languages.Starlark.Lists.PercentFormat.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Union.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists

open Silmaril.Languages.Starlark.Lists

theorem select_eq_of_selects {state : State} {selector : Attribute} {values : List Value}
    {out : Outcome Value} (ran : selector.Selects state values out) :
    selector.select values state = out := by
  cases ran with
  | @bound value method ordinary selected legacy =>
    change Attribute.finishSelection value state (selector.selectOne state.heap value) = _
    rw [Attribute.selectOne, ordinary, selected]
    simp only [Attribute.finishSelection, legacy]
  | @freshSearch value method kind text ordinary selected takes =>
    change Attribute.finishSelection value state (selector.selectOne state.heap value) = _
    rw [Attribute.selectOne, ordinary, selected]
    simp only [Attribute.finishSelection, takes]
  | @missing value ordinary selected =>
    change Attribute.finishSelection value state (selector.selectOne state.heap value) = _
    rw [Attribute.selectOne, ordinary, selected]
    rfl
  | @objectField address result selected =>
    change Attribute.finishSelection (.moduleObj address) state (state.heap.objectAttr address selector.name) = _
    rw [selected]
    cases result with
    | error => rfl
    | ok value => cases value <;> rfl
  | malformed noSingle =>
    rcases values with _ | ⟨value, _ | ⟨_, _⟩⟩
    · rfl
    · exact (noSingle value rfl).elim
    · rfl

theorem selects_select (selector : Attribute) (state : State) (values : List Value) :
    selector.Selects state values (selector.select values state) := by
  rcases values with _ | ⟨value, _ | ⟨_, _⟩⟩
  · exact .malformed (by intro _ h; cases h)
  · change selector.Selects state [value] (Attribute.finishSelection value state (selector.selectOne state.heap value))
    cases ha : value.moduleAddress? with
    | none =>
      rw [Attribute.selectOne, ha]
      cases selected : selector.bind value with
      | none => exact .missing ha selected
      | some method =>
        cases takes : Attribute.searchSelection state.boundSearchIdentity value method with
        | none => simpa only [Attribute.finishSelection, takes] using Attribute.Selects.bound ha selected takes
        | some pair =>
          rcases pair with ⟨kind, text⟩
          simpa only [Attribute.finishSelection, takes] using Attribute.Selects.freshSearch ha selected takes
    | some address =>
      have eq : value = .moduleObj address := by cases value <;> simp_all [Value.moduleAddress?]
      subst value
      change selector.Selects state [.moduleObj address]
        (Attribute.finishSelection (.moduleObj address) state (state.heap.objectAttr address selector.name))
      cases selected : state.heap.objectAttr address selector.name with
      | error => exact .objectField selected
      | ok field => cases field <;> exact .objectField selected
  · exact .malformed (by intro _ h; cases h)

private theorem apply_eq_of_percentOperands {op : Silmaril.Languages.Starlark.BinaryOp}
    {args : List Value} {template : Array UInt8} {rhs : Value}
    (selected : percentOperands op args = some (template, rhs)) :
    (ScalarOp.binary op).apply args = percentAt template rhs := by
  cases op <;> try (simp [percentOperands] at selected)
  rcases args with _ | ⟨left, _ | ⟨right, _ | ⟨_, _⟩⟩⟩ <;> try (cases selected)
  all_goals cases left <;> cases selected <;> rfl

private theorem setMinusOperands_shape {op : Silmaril.Languages.Starlark.BinaryOp}
    {args : List Value} {left right : Address} (selected : setMinusOperands op args = some (left, right)) :
    op = .sub ∧ args = [.set left, .set right] := by
  cases op <;> try (simp [setMinusOperands] at selected)
  rcases args with _ | ⟨lhs, _ | ⟨rhs, _ | ⟨third, more⟩⟩⟩
  · cases selected
  · cases lhs <;> cases selected
  · cases lhs <;> cases rhs <;> cases selected <;> exact ⟨rfl, rfl⟩
  · cases lhs <;> cases rhs <;> cases selected

private theorem setPipeOperands_shape {op : Silmaril.Languages.Starlark.BinaryOp}
    {args : List Value} {left right : Address} (selected : setPipeOperands op args = some (left, right)) :
    op = .bitOr ∧ args = [.set left, .set right] := by
  cases op <;> try (simp [setPipeOperands] at selected)
  rcases args with _ | ⟨lhs, _ | ⟨rhs, _ | ⟨third, more⟩⟩⟩
  · cases selected
  · cases lhs <;> cases selected
  · cases lhs <;> cases rhs <;> cases selected <;> exact ⟨rfl, rfl⟩
  · cases lhs <;> cases rhs <;> cases selected

private theorem setAmpOperands_shape {op : Silmaril.Languages.Starlark.BinaryOp}
    {args : List Value} {left right : Address} (selected : setAmpOperands op args = some (left, right)) :
    op = .bitAnd ∧ args = [.set left, .set right] := by
  cases op <;> try (simp [setAmpOperands] at selected)
  rcases args with _ | ⟨lhs, _ | ⟨rhs, _ | ⟨third, more⟩⟩⟩
  · cases selected
  · cases lhs <;> cases selected
  · cases lhs <;> cases rhs <;> cases selected <;> exact ⟨rfl, rfl⟩
  · cases lhs <;> cases rhs <;> cases selected

private theorem setXorOperands_shape {op : Silmaril.Languages.Starlark.BinaryOp}
    {args : List Value} {left right : Address} (selected : setXorOperands op args = some (left, right)) :
    op = .bitXor ∧ args = [.set left, .set right] := by
  cases op <;> try (simp [setXorOperands] at selected)
  rcases args with _ | ⟨lhs, _ | ⟨rhs, _ | ⟨third, more⟩⟩⟩
  · cases selected
  · cases lhs <;> cases selected
  · cases lhs <;> cases rhs <;> cases selected <;> exact ⟨rfl, rfl⟩
  · cases lhs <;> cases rhs <;> cases selected

theorem apply_eq_of_runs {op : ScalarOp} {args : Outcome (List Value)} {out : Outcome Value}
    (ran : op.Runs args out) : Outcome.resume args op.apply = out := by
  cases ran with
  | setMinus ran => exact (GoSet.differences_iff ..).mp ran
  | setPipe ran => exact (GoSet.unions_iff ..).mp ran
  | setAmp ran => exact (GoSet.intersections_iff ..).mp ran
  | setXor ran => exact (GoSet.symmetricDifferences_iff ..).mp ran
  | percent selected formatted =>
    exact (congrFun (apply_eq_of_percentOperands selected) _).trans (percentAt_eq_of_formats _ formatted)
  | select selected =>
    simpa only [Outcome.resume, ScalarOp.apply] using select_eq_of_selects selected
  | _ => rfl

theorem runs_apply (op : ScalarOp) (args : Outcome (List Value)) :
    op.Runs args (Outcome.resume args op.apply) := by
  cases args with
  | error => exact .operandError
  | ok values state =>
    cases op with
    | unary => exact .unary _ _ _
    | binary op =>
      cases selected : percentOperands op values with
      | none =>
        cases minus : setMinusOperands op values with
        | none =>
          cases pipe : setPipeOperands op values with
          | none =>
            cases amp : setAmpOperands op values with
            | none =>
              cases xor : setXorOperands op values with
              | none => exact .binary _ _ _ selected minus pipe amp xor
              | some addresses =>
                obtain ⟨left, right⟩ := addresses
                obtain ⟨rfl, rfl⟩ := setXorOperands_shape xor
                exact .setXor ((GoSet.symmetricDifferences_iff ..).mpr rfl)
            | some addresses =>
              obtain ⟨left, right⟩ := addresses
              obtain ⟨rfl, rfl⟩ := setAmpOperands_shape amp
              exact .setAmp ((GoSet.intersections_iff ..).mpr rfl)
          | some addresses =>
            obtain ⟨left, right⟩ := addresses
            obtain ⟨rfl, rfl⟩ := setPipeOperands_shape pipe
            exact .setPipe ((GoSet.unions_iff ..).mpr rfl)
        | some addresses =>
          obtain ⟨left, right⟩ := addresses
          obtain ⟨rfl, rfl⟩ := setMinusOperands_shape minus
          exact .setMinus ((GoSet.differences_iff ..).mpr rfl)
      | some operands =>
        obtain ⟨template, rhs⟩ := operands
        simp only [Outcome.resume, apply_eq_of_percentOperands selected]
        exact .percent selected ((percentFormats_iff ..).mpr rfl)
    | select selector =>
      simpa only [Outcome.resume, ScalarOp.apply] using
        ScalarOp.Runs.select (selects_select selector state values)

theorem appendAt_eq_of_appends {state : State} {address : Address} {value : Value}
    {out : Outcome Value} (ran : Appends state address value out) : appendAt address value state = out := by
  cases ran with
  | dangling missing =>
    simp [appendAt, updateCell, listElements, projectCell, getCell, missing, bind, EStateM.bind]
  | @wrongKind cell found noList =>
    cases cell with
    | mk contents frozen =>
      cases contents <;> first
      | exact (noList _ rfl).elim
      | simp [appendAt, updateCell, listElements, projectCell, getCell, found, bind, EStateM.bind,
          throw] <;> rfl
  | frozen found =>
    simp [appendAt, updateCell, listElements, projectCell, getCell, editCell, found, bind, EStateM.bind,
      pure, EStateM.pure, fromExcept]
  | active found active =>
    simp [appendAt, updateCell, listElements, projectCell, getCell, editCell, found, active,
      bind, EStateM.bind, pure, EStateM.pure, fromExcept]
  | updated found idle =>
    simp [appendAt, updateCell, listElements, projectCell, getCell, editCell, found, idle,
      bind, EStateM.bind, pure, EStateM.pure, fromExcept, Contents.sameMutableKind]

theorem appends_appendAt (state : State) (address : Address) (value : Value) :
    Appends state address value (appendAt address value state) := by
  cases found : state.heap[address]? with
  | none => exact appendAt_eq_of_appends (.dangling found) ▸ Appends.dangling found
  | some cell =>
    obtain ⟨contents, frozen⟩ := cell
    cases contents with
    | list elements =>
      cases frozen with
      | true => exact appendAt_eq_of_appends (.frozen found) ▸ Appends.frozen found
      | false =>
        by_cases active : address ∈ state.iterators
        · exact appendAt_eq_of_appends (.active found active) ▸ Appends.active found active
        · exact appendAt_eq_of_appends (.updated found active) ▸ Appends.updated found active
    | _ =>
      have ran := Appends.wrongKind (value := value) found (by intro _ h; cases h)
      exact appendAt_eq_of_appends ran ▸ ran

theorem editList_eq_of_edits {state : State} {address : Address}
    {fieldsEdit : List Value → Except Error (List Value) → Prop}
    {edit : List Value → Except Error (List Value)} {out : Outcome Unit}
    (agrees : ∀ elements result, fieldsEdit elements result ↔ edit elements = result)
    (ran : ListEdits state address fieldsEdit out) : editList address edit state = out := by
  cases ran with
  | dangling found =>
    simp [editList, editCell, getCell, found, bind, EStateM.bind]
  | frozen found =>
    simp [editList, editCell, getCell, found, bind, EStateM.bind]
  | active found active =>
    simp [editList, editCell, getCell, found, active, bind, EStateM.bind]
  | @wrongKind contents found inactive wrong =>
    cases contents <;> first
    | exact (wrong _ rfl).elim
    | simp [editList, editCell, getCell, found, inactive, bind, EStateM.bind]
  | editError found inactive read =>
    simp [editList, editCell, getCell, found, inactive, (agrees ..).mp read, bind, EStateM.bind]
    rfl
  | edited found inactive read =>
    simp [editList, editCell, getCell, found, inactive, (agrees ..).mp read, bind, EStateM.bind]
    rfl

theorem edits_editList (state : State) (address : Address)
    {fieldsEdit : List Value → Except Error (List Value) → Prop}
    (edit : List Value → Except Error (List Value))
    (agrees : ∀ elements result, fieldsEdit elements result ↔ edit elements = result) :
    ListEdits state address fieldsEdit (editList address edit state) := by
  have exactEdit (out : Outcome Unit) (ran : ListEdits state address fieldsEdit out) :=
    editList_eq_of_edits agrees ran ▸ ran
  cases found : state.heap[address]? with
  | none => exact exactEdit _ (.dangling found)
  | some cell =>
    obtain ⟨contents, frozen⟩ := cell
    cases frozen with
    | true => exact exactEdit _ (.frozen found)
    | false =>
      by_cases active : address ∈ state.iterators
      · exact exactEdit _ (.active found active)
      · cases contents with
        | list elements =>
          cases read : edit elements with
          | error => exact exactEdit _ (.editError found active ((agrees ..).mpr read))
          | ok => exact exactEdit _ (.edited found active ((agrees ..).mpr read))
        | _ => exact exactEdit _ (.wrongKind found active (by intro _ h; cases h))

theorem clearDict_eq_of_clears {state : State} {address : Address}
    {out : Outcome Unit} (ran : DictClears state address out) : clearDict address state = out := by
  cases ran with
  | dangling found =>
    simp [clearDict, editCell, getCell, found, bind, EStateM.bind]
  | frozen found =>
    simp [clearDict, editCell, getCell, found, bind, EStateM.bind]
  | active found active =>
    simp [clearDict, editCell, getCell, found, active, bind, EStateM.bind]
  | @wrongKind contents found idle wrong =>
    cases contents <;> first
    | exact (wrong _ rfl).elim
    | simp [clearDict, editCell, getCell, found, idle, bind, EStateM.bind, Contents.sameMutableKind]
  | cleared found idle =>
    simp [clearDict, editCell, getCell, found, idle, bind, EStateM.bind, Contents.sameMutableKind]

theorem clears_clearDict (state : State) (address : Address) :
    DictClears state address (clearDict address state) := by
  have total (out : Outcome Unit) (ran : DictClears state address out) :=
    clearDict_eq_of_clears ran ▸ ran
  cases found : state.heap[address]? with
  | none => exact total _ (.dangling found)
  | some cell =>
    obtain ⟨contents, frozen⟩ := cell
    cases frozen with
    | true => exact total _ (.frozen found)
    | false =>
      by_cases active : address ∈ state.iterators
      · exact total _ (.active found active)
      · cases contents with
        | dict => exact total _ (.cleared found active)
        | _ => exact total _ (.wrongKind found active (by intro _ h; cases h))

end Silmaril.Proofs.Languages.Starlark.Lists

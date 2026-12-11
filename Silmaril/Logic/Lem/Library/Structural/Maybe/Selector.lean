module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Library.Adapter.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # The two branches of the parsed Maybe_extra selector -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Selector
open Core Shallow Structural.Source
set_option maxRecDepth 40000

def inputs := lem_files% [
"maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a",
"basic_classes.lem" => "declare {isabelle;ocaml;hol;coq} rename module = lem_basic_classes\x20",
"assert_extra.lem" => "val failwith: forall 'a. string -> 'a",
"maybe_extra.lem" => "open import Basic_classes Maybe Assert_extra
val fromJust : forall 'a. maybe 'a -> 'a
let fromJust op = match op with | Just v -> v | Nothing -> failwith \"fromJust of Nothing\" end"]

variable (D : TypeModel) (h : (group old).Realizes (Scalar.types D))
def hooks :=
  let lib := ((check.plan h).withPatterns .hol).combine (Adapter.adapter .hol D) rfl
  (lib.combine (Directives.Linker.adapter .hol _) rfl).hooks

def link := inputs.link _ (Scalar.types D) (hooks D h) (by lem_rfl)

def selector := (value? (link D h).development ["Maybe_extra", "fromJust"]
  ⟨1, .arr (nominal 0) (.param 0)⟩).get (by lem_rfl)

theorem selector_code (δ : TyEnv 1) :
    (selector D h).apply δ = rows h (k := 0) δ (δ 0).point id := by lem_rfl

theorem selected (δ : TyEnv 1) (x : Option (δ 0).carrier) :
    (selector D h).apply δ (rep h (k := 0) δ x) = x.getD (δ 0).point := by
  rw [selector_code]; erw [rows_rep]; cases x <;> rfl

/-- The payload equation holds for all total completions of THE or Option.the.
The missing branch is the sole possible source of disagreement. -/
theorem completion_iff (δ : TyEnv 1) (f : Option (δ 0).carrier → (δ 0).carrier)
    (present : ∀ x, f (some x) = x) :
    (∀ x, (selector D h).apply δ (rep h (k := 0) δ x) = f x) ↔ f none = (δ 0).point := by
  constructor
  · intro all; exact (all none).symm.trans (selected D h δ none)
  · intro e x; rw [selected]; cases x <;> simp [e, present] <;> rfl

/-- A scalar-preserving nominal allocation witnesses the hypotheses. -/
def checked := ((group old).check?).get (by lem_rfl)
@[instance_reducible] def model := checked.install (Scalar.types .unit)

theorem scalarModel : Scalar.Realizes model :=
  (Scalar.realizes_types .unit).congr fun c hc => checked.install_other _ c
    (fun i e => (show ∀ j, (header old).head j ∉ Scalar.heads by decide +kernel) i (e.symm ▸ hc))

theorem witness : (group old).Realizes (Scalar.types model) :=
  scalarModel.eq_types.symm ▸ checked.realizes _

/-- Both selectors return the payload on Just, yet disagree on this Boolean input. -/
example :
    let δ : TyEnv 1 := fun _ => ⟨Bool, false⟩
    (selector model witness).apply δ (rep witness (k := 0) δ none) ≠ (none : Option Bool).getD true := by
  dsimp only
  rw [selected]; exact Bool.false_ne_true

end Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Selector

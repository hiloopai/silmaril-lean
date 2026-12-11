module

import Silmaril.Logic.Lem.Inference.Thms
import Silmaril.Logic.Lem.Core.Library.Defs
meta import Silmaril.Logic.Lem.Inference.Defs
meta import Silmaril.Logic.Lem.Core.Library.Defs

/-! # Rank-one applications, rigid signatures and local binding -/

namespace Silmaril.Logic.Lem.Inference

private abbrev F := Core.Data.fragment.sum Core.Lists.fragment
private abbrev E := Expr F

private def identity : E 0 := .lam (.var 0)
private def applyFn : E 0 := .lam (.lam (.app (.var 1) (.var 0)))

private def schemeOf (e : E 0) : Option Core.Scheme := (generalize e).map Sigma.fst

#guard schemeOf identity == some ⟨1, .arr (.param 0) (.param 0)⟩
#guard schemeOf applyFn == some ⟨2, .arr (.arr (.param 0) (.param 1)) (.arr (.param 0) (.param 1))⟩
#guard schemeOf (.letIn identity (.app (.var 0) (.bool true))) == some ⟨0, .bool⟩

/- Make the generalized identity available as a global. Each reference in
`id id true` needs its own instance. Run the recovered intrinsic term. -/
private inductive Single (s : Core.Scheme) : Core.Scheme → Type where
  | sym : Single s s

local instance : Core.TypeModel := Core.TypeModel.unit

private def nested : Option Bool := do
  let ⟨s, body⟩ ← generalize identity
  let G : Core.Fragment := ⟨Single s⟩
  let model : Core.Model G := fun _ c =>
    match c with
    | .sym => body.value (Core.Data.model.sum Core.Lists.model)
  let id : Expr G 0 := .global (Single.sym (s := s))
  let t ← check (n := 0) Fin.elim0 (.app (.app id id) (.bool true)) .bool
  return t.value model Fin.elim0

#guard nested == some true

private def nil {d} : E d := .global (.inr Core.Lists.Sym.nil)
private def singleton {d} (x : E d) : E d := .app (.app (.global (.inr Core.Lists.Sym.cons)) x) nil
private def pair {d} (x y : E d) : E d := .app (.app (.global (.inl Core.Data.Sym.pair)) x) y

private def lists := pair (singleton (.bool true)) (singleton (singleton (.bool false))) (d := 0)
#guard schemeOf lists == some ⟨0, .prod (.list .bool) (.list (.list .bool))⟩

private def rigidId : Core.Ty 1 := .arr (.param 0) (.param 0)
#guard (check Fin.elim0 identity rigidId).isSome
#guard (check Fin.elim0 (.lam (.bool true) : E 0) rigidId).isNone

/- Open contexts and signatures share rigid type parameters. -/
private def ctx : Core.Ctx 2 1 := fun _ => .param 1
#guard (check ctx (.var 0 : E 1) (.param 1)).isSome
#guard (check ctx (.var 0 : E 1) (.param 0)).isNone

/- No recursive types, no application of a Boolean, no local polymorphism. -/
#guard (schemeOf (.lam (.app (.var 0) (.var 0)))).isNone
#guard (schemeOf (.app (.bool true) (.bool false))).isNone
#guard (schemeOf (.letIn identity (.app (.app (.var 0) (.var 0)) (.bool true)))).isNone
#guard (schemeOf (.letIn identity
  (pair (.app (.var 0) (.bool true)) (.app (.var 0) (singleton (.bool false)))))).isNone

/- The result is Boolean but the element type of the empty list is undetermined. -/
private def hidden : E 0 := .app (.lam (.bool true)) nil
#guard (infer (n := 0) Fin.elim0 hidden).map (·.type.scheme) == some ⟨0, .bool⟩
#guard (check (n := 0) Fin.elim0 hidden .bool).isNone
#guard (generalize hidden).isNone

/- A saturated nominal family. Type arguments unify recursively while
the module path and the evaluated size stay rigid. -/
private def sized {n} (modName : String) (size : Nat) (a : Core.Ty n) : Core.Ty n :=
  .named ⟨[modName], "box", 1, 1⟩ (fun _ => size) (fun _ => a)

private abbrev unbox : Core.Scheme := ⟨1, .arr (sized "A" 4 (.param 0)) (.param 0)⟩

private def readBox : Expr ⟨Single unbox⟩ 1 := .app (.global Single.sym) (.var 0)

#guard (check (n := 0) (fun _ => sized "A" 4 .bool) readBox .bool).isSome
#guard (check (n := 0) (fun _ => sized "B" 4 .bool) readBox .bool).isNone
#guard (check (n := 0) (fun _ => sized "A" 5 .bool) readBox .bool).isNone
#guard (check (n := 0) (fun _ => sized "A" 4 .nat) readBox .bool).isNone
#guard (generalize (.lam readBox)).map Sigma.fst == some unbox

-- The declaration and erased scheme for Maybe can use different empty
-- size functions. Read the transported index to test both kernel reductions.
private abbrev maybeHead : Core.TypeCtor := ⟨["Maybe"], "maybe", 1, 0⟩

example :
    Unify.decompose (.con (.named maybeHead (fun _ => 0)) (fun _ => .var 2) : Pattern 0)
      (.con (.named maybeHead Fin.elim0) (fun i => .var i.val)) = some [(2, .var 0)] := rfl

-- A constructor and its inferred operand must agree under the nominal
-- binder. Compare the functions themselves, with the argument still open.
private def optionScheme : Core.Scheme := ⟨1, .named maybeHead Fin.elim0 Core.Ty.param⟩

example {m : Nat} (ρ : Nat → Core.Ty m) (k : Nat) :
    (generate (n := 0) Fin.elim0 k (.global (.sym : Single optionScheme _) : Expr ⟨Single optionScheme⟩ 0)).link ρ =
      .global ⟨optionScheme, .sym, fun _ => ρ k⟩ := rfl

example {m : Nat} (ρ : Nat → Core.Ty m) :
    Pattern.decode (n := 0) Fin.elim0 ρ (.con (.named maybeHead Fin.elim0) (fun i => .var i.val)) =
      .named maybeHead Fin.elim0 (fun _ => ρ 0) := rfl

-- Specialize a global at a rigid parameter of an open context.
private def nothing : Expr ⟨Single optionScheme⟩ 0 := .global .sym
private def openOpt : Core.Ty 2 := .named maybeHead Fin.elim0 (fun _ => .param 1)

example : (check Fin.elim0 nothing openOpt).map Core.Term.erase =
    some (.global ⟨optionScheme, .sym, fun _ => .param 1⟩) := by rfl'

-- A nullary constructor such as LT can appear in an open Ord instance.
private abbrev ordering : Core.TypeCtor := ⟨["Basic_classes"], "ordering", 0, 0⟩
private def tag : Core.Scheme := ⟨0, .named ordering (fun _ => 0) Core.Ty.param⟩
private def lt : Expr ⟨Single tag⟩ 0 := .global .sym

example {n m} (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m) :
    Pattern.decode δ ρ (instantiate tag 0) = .named ordering (fun _ => 0) (fun _ => .bool) := rfl

example : (check (n := 1) Fin.elim0 lt (.named ordering (fun _ => 0) (fun _ => .bool))).map
    Core.Term.erase = some (.global ⟨tag, .sym, fun _ => .bool⟩) := by rfl'

-- The larger functions need only agree extensionally at an unspecified
-- arity. At a concrete arity the whole function reduces, including
-- under substitution and with unevaluated, distinct arguments.
example {n k} (f : Fin (k + 2) → Core.Ty n) : Core.nominalArgs .bool f = f :=
  Core.nominalArgs_eq _ f

private abbrev sumHead : Core.TypeCtor := ⟨["Either"], "either", 2, 0⟩
private def sumScheme : Core.Scheme := ⟨2, .named sumHead (fun _ => 0) Core.Ty.param⟩
private def sumValue : Expr ⟨Single sumScheme⟩ 0 := .global .sym
private def swapped : Core.Ty 2 := .named sumHead (fun _ => 0) (Core.args₂ (.param 1) (.param 0))

example : (check Fin.elim0 sumValue swapped).map Core.Term.erase =
    some (.global ⟨sumScheme, .sym, Core.args₂ (.param 1) (.param 0)⟩) := by rfl'

private abbrev three : Core.TypeCtor := ⟨["Test"], "three", 3, 0⟩

example {m : Nat} (ρ : Nat → Core.Ty m) :
    Pattern.decode (n := 0) Fin.elim0 ρ (.con (.named three Fin.elim0) (fun i => .var i.val)) =
      .named three Fin.elim0 (Fin.cases (ρ 0) (Core.args₂ (ρ 1) (ρ 2))) := rfl

private abbrev sizedHead : Core.TypeCtor := ⟨["Test"], "sized", 1, 1⟩

example : decide ((.named sizedHead (fun _ => 0) : Head 0) =
    .named sizedHead (fun _ => 1)) = false := rfl

end Silmaril.Logic.Lem.Inference

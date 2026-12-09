module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

/-! # Tests of the conditional flattenings

Kernel-checked (`rfl`) evaluations of the structural `flattenConditionals` and
`flattenSelected`: a single function field (the shape of a condition-free singleton
module), and a nested conditional, where they keep source order, take both branches
(`flattenConditionals`) or the selected one, and drop a conditional the selection does
not reach. -/

namespace Silmaril.Wasm.Wax.Full.Lower.FlattenTests

open Silmaril.Wasm.Wax.Full

open Target

/-- Kernel smoke test: one function field, whatever its contents, flattens to itself. -/
example (n : Ident) (typ : Option Ident) (sign : Option FuncType)
    (body : Option Label × List (Instr Loc)) (attrs : List Attribute) (l : Loc) :
    flattenConditionals [⟨.func n typ sign body attrs, l⟩] = [⟨.func n typ sign body attrs, l⟩] :=
  rfl

example (sel : Selection) (n : Ident) (typ : Option Ident) (sign : Option FuncType)
    (body : Option Label × List (Instr Loc)) (attrs : List Attribute) (l : Loc) :
    flattenSelected sel [⟨.func n typ sign body attrs, l⟩] =
      [⟨.func n typ sign body attrs, l⟩] :=
  rfl

def tleaf (n : String) : Target.Text.ModuleField := .featureAnnotation n
def tif (c : String) (th : List Target.Text.ModuleField)
    (el : Option (List Target.Text.ModuleField)) : Target.Text.ModuleField :=
  .moduleIf (.var c) th el

/-- A flat guarded field list keeps order and advances no node counter. -/
example : flattenGuarded [tleaf "a", tleaf "b"] [] 0 =
    ([([], tleaf "a"), ([], tleaf "b")], 0) := rfl

/-- Nested fields keep then-before-else order and number conditionals in traversal order. -/
example : flattenGuarded
    [tleaf "a", tif "x" [tleaf "b", tif "y" [tleaf "c"] (some [tleaf "d"])]
      (some [tleaf "e"]), tleaf "f"] [] 0 =
    ([([], tleaf "a"),
     ([(0, .var "x", true)], tleaf "b"),
     ([(0, .var "x", true), (1, .var "y", true)], tleaf "c"),
     ([(0, .var "x", true), (1, .var "y", false)], tleaf "d"),
     ([(0, .var "x", false)], tleaf "e"),
     ([], tleaf "f")], 2) := by with_unfolding_all rfl

/-- An incoming guard and counter are preserved across an omitted else and the following node. -/
example : flattenGuarded
    [tif "x" [tleaf "b"] none, tif "y" [tleaf "c"] (some [tleaf "d"])]
    ([(7, .var "outer", false)] : Guard) 5 =
    ([( [(7, .var "outer", false), (5, .var "x", true)], tleaf "b"),
       ([(7, .var "outer", false), (6, .var "y", true)], tleaf "c"),
       ([(7, .var "outer", false), (6, .var "y", false)], tleaf "d")], 7) := by
  with_unfolding_all rfl

/-- A flat and a nested quick smoke keep the structural walker within ordinary stack depth. -/
def flatSmoke : List Target.Text.ModuleField := List.replicate 128 (tleaf "flat")
def nestedSmoke : Nat → List Target.Text.ModuleField
  | 0 => [tleaf "nested"]
  | n + 1 => [tif "deep" (nestedSmoke n) none]

set_option maxRecDepth 10000 in
example : (flattenGuarded flatSmoke [] 0).1.length = 128 := by with_unfolding_all rfl

set_option maxRecDepth 10000 in
example : (flattenGuarded (nestedSmoke 128) [] 0).2 = 128 := by with_unfolding_all rfl

def at_ (i : Nat) : Loc := ⟨i, i + 1⟩
def leaf (i : Nat) : Located (ModuleField Loc) := ⟨.moduleAnnotation [], at_ i⟩
def cond (i : Nat) (th : List (Located (ModuleField Loc)))
    (el : Option (List (Located (ModuleField Loc)))) : Located (ModuleField Loc) :=
  ⟨.conditional (.version 0 0 0) ⟨th, at_ (i + 100)⟩ (el.map (⟨·, at_ (i + 200)⟩)), at_ i⟩

/-- `leaf 0; if₁ { leaf 2; if₃ { leaf 4 } else { leaf 5 } } else { leaf 6 }; leaf 7`. -/
def nested : List (Located (ModuleField Loc)) :=
  [leaf 0, cond 1 [leaf 2, cond 3 [leaf 4] (some [leaf 5])] (some [leaf 6]), leaf 7]

/-- Both branches of every conditional, in source order (kernel-checked). -/
example : flattenConditionals nested = [leaf 0, leaf 2, leaf 4, leaf 5, leaf 6, leaf 7] := rfl

/-- The selected branches; the inner conditional is not reached and contributes nothing. -/
example : flattenSelected (fun l => if l == at_ 1 then some true else none) nested =
    [leaf 0, leaf 2, leaf 7] := rfl

/-- The else-branch of the outer conditional; the inner one is not on it. -/
example : flattenSelected (fun l => if l == at_ 1 then some false else none) nested =
    [leaf 0, leaf 6, leaf 7] := rfl

/-- Both reached: the outer then-branch and the inner else-branch. -/
example : flattenSelected (fun l => if l == at_ 1 then some true
    else if l == at_ 3 then some false else none) nested =
    [leaf 0, leaf 2, leaf 5, leaf 7] := rfl

/-- A conditional without an else-branch selected `false` contributes nothing. -/
example : flattenSelected (fun _ => some false) [cond 1 [leaf 2] none, leaf 3] = [leaf 3] := rfl

end Silmaril.Wasm.Wax.Full.Lower.FlattenTests

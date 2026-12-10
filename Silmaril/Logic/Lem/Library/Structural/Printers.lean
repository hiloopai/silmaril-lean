module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Tags.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # External printer sites in Maybe, Either, Tuple and their clients

These sites retain the linked source implementation. In particular, a
recognized selector token supplies no equation about the missing case.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural
open Core Elaboration

def descriptionScheme : Scheme := ⟨1, .arr (.arr (.param 0) .bool) (Maybe.ty (.param 0))⟩

structure Printer where
  token : String
  scheme : Scheme
  permutation : List Nat := []
  constructor : Bool := false

local notation "α₀" => Ty.param 0
local notation "α₁" => Ty.param 1
local notation "α₂" => Ty.param 2

/-- An empty permutation denotes a bare constant. The HOL case operators
take the scrutinee first, unlike the source and Isabelle operators. -/
def printer (t : Surface.Target) (key : Key) : Option Printer := do
  guard (t == .hol || t == .isabelle)
  let dst (hol isa : String) := if t == .hol then hol else isa
  let order := if t == .hol then [2, 0, 1] else []
  match key with
  | ["Maybe", "Nothing"] => return ⟨dst "NONE" "None", ⟨1, Maybe.ty α₀⟩, [], true⟩
  | ["Maybe", "Just"] => return ⟨dst "SOME" "Some", ⟨1, .arr α₀ (Maybe.ty α₀)⟩, [], true⟩
  | ["Maybe", "maybe"] => return ⟨dst "option_CASE" "case_option",
      ⟨2, .arr α₁ (.arr (.arr α₀ α₁) (.arr (Maybe.ty α₀) α₁))⟩, order, false⟩
  | ["Maybe", "isJust"] | ["Maybe", "isNothing"] =>
    guard (t == .hol)
    return {token := if key.getLast? == some "isJust" then "IS_SOME" else "IS_NONE",
            scheme := ⟨1, .arr (Maybe.ty α₀) .bool⟩}
  | ["Maybe", "map"] => return {
      token := dst "OPTION_MAP" "map_option",
      scheme := ⟨2, .arr (.arr α₀ α₁) (.arr (Maybe.ty α₀) (Maybe.ty α₁))⟩}
  | ["Maybe", "bind"] => return {
      token := dst "OPTION_BIND" "Option.bind",
      scheme := ⟨2, .arr (Maybe.ty α₀) (.arr (.arr α₀ (Maybe.ty α₁)) (Maybe.ty α₁))⟩}
  | ["Maybe_extra", "fromJust"] => return {token := dst "THE" "Option.the", scheme := ⟨1, .arr (Maybe.ty α₀) α₀⟩}
  | ["Function_extra", "THE"] => return {token := dst "$THE" "The_opt", scheme := descriptionScheme}
  | ["Either", "Left"] => return ⟨dst "INL" "Inl", ⟨2, .arr α₀ (Either.ty α₀ α₁)⟩, [], true⟩
  | ["Either", "Right"] => return ⟨dst "INR" "Inr", ⟨2, .arr α₁ (Either.ty α₀ α₁)⟩, [], true⟩
  | ["Either", "either"] => return ⟨dst "sum_CASE" "case_sum",
      ⟨3, .arr (.arr α₀ α₂) (.arr (.arr α₁ α₂) (.arr (Either.ty α₀ α₁) α₂))⟩, order, false⟩
  | ["Either", "isLeft"] | ["Either", "isRight"] =>
    guard (t == .hol)
    return {token := if key.getLast? == some "isLeft" then "ISL" else "ISR",
            scheme := ⟨2, .arr (Either.ty α₀ α₁) .bool⟩}
  | ["Either", "partitionEither"] =>
    guard (t == .isabelle)
    return {token := "sum_partition", scheme := ⟨2, .arr (.list (Either.ty α₀ α₁)) (.prod (.list α₀) (.list α₁))⟩}
  | ["Tuple", "fst"] => return {token := dst "FST" "fst", scheme := ⟨2, .arr (.prod α₀ α₁) α₀⟩}
  | ["Tuple", "snd"] => return {token := dst "SND" "snd", scheme := ⟨2, .arr (.prod α₀ α₁) α₁⟩}
  | ["Tuple", "curry"] => return {
      token := dst "CURRY" "curry",
      scheme := ⟨3, .arr (.arr (.prod α₀ α₁) α₂) (.arr α₀ (.arr α₁ α₂))⟩}
  | ["Tuple", "uncurry"] => return {
      token := dst "UNCURRY" "case_prod",
      scheme := ⟨3, .arr (.arr α₀ (.arr α₁ α₂)) (.arr (.prod α₀ α₁) α₂)⟩}
  | ["Tuple", "swap"] =>
    guard (t == .hol)
    return {token := "SWAP", scheme := ⟨2, .arr (.prod α₀ α₁) (.prod α₁ α₀)⟩}
  | _ => none

def Printer.spine (p : Printer) (names : List String) : List Nat → Surface.ExprNode → Bool
  | [], .backend text => text == p.token
  | i :: is, .app f ⟨_, .ident ⟨x, []⟩⟩ => names[i]? == some x.val && p.spine names is f.val
  | _, _ => false

inductive Variant where
  | maybe
  | either

def Variant.head : Variant → TypeCtor
  | .maybe => Maybe.head
  | .either => Either.head

def Variant.schema : Variant → List TypeCtor → Datatype.Adapter.Schema
  | .maybe => Maybe.schema
  | .either => Either.schema

def Variant.required : Key → Option Variant
  | ["Maybe"] | ["Maybe_extra"] | ["Function_extra"] => some .maybe
  | ["Either"] => some .either
  | _ => none

def Variant.token? : List Surface.Param → Surface.TypeNode → Option Variant
  | [.ty x], .backend "option" [⟨_, .var y⟩] => if x.val == y then some .maybe else none
  | [], .backend "sum" [] => some .either
  | _, _ => none

def imports : Surface.Target → Key → Option (List String)
  | .hol, ["Either"] => some ["sumTheory"]
  | .hol, ["Function_extra"] => some ["lemTheory"]
  | .isabelle, ["Function_extra"] => some ["$LIB_DIR/Lem"]
  | _, _ => none

inductive Site where
  | theory
  | ty (v : Variant)
  | term (key : Key) (p : Printer)
  | comparison (r : Maybe.Comparison)

def Site.variant : Site → Option Variant
  | .theory => none
  | .ty v => some v
  | .comparison _ => some .maybe
  | .term key _ => Variant.required key.dropLast

def Site.label : Site → String
  | .theory => "backend imports"
  | .ty v => "target_rep type " ++ v.head.name
  | .comparison r => "target_rep " ++ r.name
  | .term k _ => "target_rep " ++ k.getLastD ""

def Site.publication (x : Site) : Publication := {metadata := [x.label]}

/-- The source key, target spelling, arity and argument order are all
significant. No backend text becomes a source binding. -/
def identify (t : Surface.Target) (s : Scope) (node : Surface.DeclNode) : Option Site := do
  guard (t == .hol || t == .isabelle)
  guard (active t node)
  let site ← match node with
    | .backendModules .openImport _ names => do
      guard (imports t s.path == some names)
      pure Site.theory
    | .directive (.typeRep _ id xs rhs) => do
      let v ← Variant.token? xs rhs.val
      guard (s.path == v.head.modulePath && s.visible.typeAt (components id) == some v.head)
      pure (.ty v)
    | .directive (.termRep _ .function id xs (.replacement rhs)) => do
      let ⟨k, _⟩ ← (s.visible.resolve id.root.span (components id)).toOption
      guard (s.path == k.dropLast && !Directives.Linker.locked t s.visible id k)
      if t == .isabelle && s.path == ["Maybe"] then
        if let [x] := xs then
          if let some r := Maybe.Comparison.read s.visible x.val rhs.val then
            guard (k == r.subject && Directives.Linker.formalsOK s.visible [Directives.variablePattern x])
            return .comparison r
      let p ← printer t k
      guard (!p.constructor || s.visible.constructorAt (components id) == some k)
      guard (xs.length == p.permutation.length && Directives.Linker.formalsOK s.visible (xs.map Directives.variablePattern))
      guard (p.spine (xs.map (·.val)) p.permutation.reverse rhs.val)
      pure (.term k p)
    | _ => none
  guard ((s.exports.symbols.sources.lookup (s.key site.label)).isNone)
  return site

end Silmaril.Logic.Lem.Library.Structural

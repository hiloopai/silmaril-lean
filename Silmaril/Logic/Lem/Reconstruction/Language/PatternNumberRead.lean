module

public import Silmaril.Logic.Lem.Reconstruction.Language.PatternMethods

/-! # Recovering closed pattern dictionaries from source registrations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Number
open Core Elaboration
open Classes.Adapter (hasMetadata numeralClass conversionKey methodKey)
variable {n : Nat} {notes : Notes}

def method? (v : Valid notes) (path key : Key) (a b : Ty n) (fuel : Nat) :
    Option (Method v path key a b) :=
  match h : (context notes).methods.lookup key with
  | none => none
  | some ⟨c, i⟩ =>
    if ok : c.path = path ∧ methodKey c i = key ∧
        (context notes).replacements.lookup key = none ∧ c.field a i = b then
      match eq : Classes.resolve (entries v) fuel ⟨c, a⟩ with
      | .found tree =>
        if empty : tree.requirements = [] then
          some ⟨c, i, ok.1, h, ok.2.1, ok.2.2.1, ok.2.2.2,
            ⟨tree, Classes.resolve_selected eq, by simp [empty]⟩⟩
        else none
      | .missing | .exhausted => none
    else none

/-- Bounded instance search is a sufficient test. Typing uses
the underlying evidence and has no fuel bound. -/
def read? (notes : Notes) (ns : Namespace) (a : Ty n) (fuel := 256) :
    Option (Methods notes ns a) := do
  if ok : Valid notes ∧ hasMetadata numeralClass.path ns ∧ Classes.Grouping.clear a ∧ Classes.isParam a = false then
    let conv ← method? ok.1 numeralClass.path conversionKey a (.arr Library.Scalar.numeral a) fuel
    if num : conv.cls = numeralClass then
      let le ← method? ok.1 ["Basic_classes", "Ord"] ["Basic_classes", "<="] a (.arr a (.arr a .bool)) fuel
      let sub ← method? ok.1 ["Num", "NumMinus"] ["Num", "-"] a (.arr a (.arr a a)) fuel
      return ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, conv, num, le, sub⟩
    else none
  else none

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Number

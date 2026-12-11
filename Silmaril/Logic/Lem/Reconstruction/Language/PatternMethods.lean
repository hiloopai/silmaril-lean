module

public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Calls
public import Silmaril.Logic.Lem.Pattern.Number.Terms

/-! # Selecting the implicit operations of numeric patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns

open Core Elaboration
open Classes.Adapter (methodKey numeralClass conversionKey)
abbrev Notes := List Classes.Adapter.Note

namespace Number
variable {notes : Notes} {n : Nat} {a b : Ty n}

abbrev context (notes : Notes) := (Qualified.inventory { ordinary := notes }).context

/-- Only named factories, with their exact builder schemes, can occur
in the evidence for a closed method projection. -/
inductive Factory (notes : Notes) : Scheme → Type
  | mk (k : Key) (p : Classes.Profile) (h : (k,p) ∈ (context notes).factories) : Factory notes p.builder.lower

def fragment (notes : Notes) : Fragment := ⟨Factory notes⟩
def names : Fragment := ⟨fun _ => Key⟩
def keys : Hom (fragment notes) names
  | _, .mk k _ _ => k

def slots (g : Store) : Hom (fragment g.ordinary) (Qualified.fragment g)
  | _, .mk k p h => .factory k p h

abbrev Valid (notes : Notes) := Qualified.Valid {ordinary := notes}

def entries (v : Valid notes) : List (Classes.Entry (fragment notes)) :=
  (context notes).factories.attach.map fun (x : {e // e ∈ (context notes).factories}) =>
    ⟨x.val.2, v x.val x.property, .mk x.val.1 x.val.2 x.property⟩

structure Method (v : Valid notes) (path key : Key) (a b : Ty n) where
  cls : Classes.Class
  index : cls.Field
  identity : cls.path = path
  found : (context notes).methods.lookup key = some ⟨cls, index⟩
  key_eq : methodKey cls index = key
  original : (context notes).replacements.lookup key = none
  result : cls.field a index = b
  dictionary : Numeric.Adapter.Constrained.Dictionary (Γ := Fin.elim0) (entries v) (fun _ => none) ⟨cls, a⟩

/-- The pin uses the same three constraints for literal and offset
patterns. Implicit absolute methods are independent of local spellings. -/
structure Methods (notes : Notes) (ns : Namespace) (a : Ty n) where
  valid : Valid notes
  visible : Classes.Adapter.hasMetadata numeralClass.path ns
  clear : Classes.Grouping.clear a
  concrete : Classes.isParam a = false
  convert : Method valid numeralClass.path conversionKey a (.arr Library.Scalar.numeral a)
  numeral : convert.cls = numeralClass
  le : Method valid ["Basic_classes","Ord"] ["Basic_classes","<="] a (.arr a (.arr a .bool))
  sub : Method valid ["Num","NumMinus"] ["Num","-"] a (.arr a (.arr a a))

variable {D : TypeModel} {v : Valid notes} {path key : Key} {ns : Namespace} {F : Fragment}

/-- Interpret the selected factory tree and read the specified
component of the resulting dictionary. -/
def Method.value (u : Method v path key a b) (A : @Model D names) (δ : TyEnv n) : Val δ b :=
  u.result ▸ Classes.Dictionary.get δ (u.dictionary.value (A.reduct keys) δ (fun i => i.elim0)) u.index

def Method.code (u : Method v path key a b) (f : Hom (fragment notes) F) (data : Hom Data.fragment F) :
    Pattern.Closed F b :=
  u.result ▸ Classes.Dictionary.project data (u.dictionary.val.map f) u.index

def Methods.code (u : Methods notes ns a) (f : Hom (fragment notes) F) (data : Hom Data.fragment F)
    (payload : Pattern.Closed F (Library.Scalar.numeral : Ty n)) : Pattern.Number.Ops F a :=
  ⟨.app (u.convert.code f data) payload, u.le.code f data, u.sub.code f data⟩

end Number
end Silmaril.Logic.Lem.Reconstruction.Language.Patterns

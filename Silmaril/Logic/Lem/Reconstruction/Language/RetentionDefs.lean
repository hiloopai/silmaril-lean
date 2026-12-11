module

public import Silmaril.Logic.Lem.Reconstruction.Language.Terms

/-! # Agreement of source valuations on shared canonical identities -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {g u : Store} {D : TypeModel}

/-- Changing a registration proof does not change a symbol. Erased
schemes alone cannot distinguish methods, factories or size instances. -/
inductive Qualified.Slot.Same : {s : Scheme} → Qualified.Slot g s → Qualified.Slot u s → Prop
  | value {k q x y} : Same (.value k q x) (.value k q y)
  | method {c i x y} : Same (.method c i x) (.method c i y)
  | factory {k p x y} : Same (.factory k p x) (.factory k p y)
  | family {k q x y ν ok} : Same (.family k q x ν ok) (.family k q y ν ok)
  | lengthFactory {k c width a b x y} : Same (.lengthFactory k c width a x) (.lengthFactory k c width b y)

/-- Agreement wherever both stores supply the same symbol. This imposes
no equality between different instances of the same erased type. -/
structure Valuation.Retains (A : Valuation D g) (B : Valuation D u) : Prop where
  plain (k : Key) (s : Scheme) (x : g.known k s) (y : u.known k s) :
    A.plain s ⟨k, x⟩ = B.plain s ⟨k, y⟩
  qualified {s : Scheme} {x : Qualified.Slot g s} {y : Qualified.Slot u s} :
    x.Same y → A.qualified s x = B.qualified s y

end Silmaril.Logic.Lem.Reconstruction.Language

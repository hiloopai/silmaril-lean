module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Defs

/-! # Primitive-free implementations of the sized vector signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church
open Core (Term TypeModel TyEnv Val)

abbrev elem : Core.Ty 1 := .param 0

/-- Only the type parameter, arrows and Bool occur in these types. -/
def result : {s : Core.Scheme} → Sym s → Core.Ty s.arity
  | _, .bitLit _ => .bool
  | _, .empty => code elem 0
  | _, .cons w => .arr elem (.arr (code elem w) (code elem (w+1)))
  | _, .get w _ => .arr (code elem w) elem
  | _, .sub w _ count _ => .arr (code elem w) (code elem count)

def body : {s : Core.Scheme} → (c : Sym s) → Term pure Fin.elim0 (result c)
  | _, .bitLit b => .bool b
  | _, .empty => empty elem
  | _, .cons w => cons elem w
  | _, .get w i => get elem w i
  | _, .sub w lo count fits => gather elem w count (Pattern.sliceIndex lo count fits)

/-- Pass vectors in their canonical encoding and read back all returned
coordinates. The target interpretation U need not interpret the nominal
vector or bit heads as the source does. -/
def observe (T U : TypeModel) : {s : Core.Scheme} → (c : Sym s) → (δ : TyEnv s.arity) →
    @Val _ U δ (result c) → @Val _ (types T) δ s.body
  | _, .bitLit _, _, x => x
  | _, .empty, δ, x => decode (T := U) elem 0 δ x
  | _, .cons w, δ, f => fun x xs => decode (T := U) elem (w+1) δ (f x (encode (T := U) elem w δ xs))
  | _, .get w _, δ, f => fun xs => f (encode (T := U) elem w δ xs)
  | _, .sub w _ count _, δ, f => fun xs => decode (T := U) elem count δ (f (encode (T := U) elem w δ xs))

end Silmaril.Logic.Lem.Numeric.Vector.Church

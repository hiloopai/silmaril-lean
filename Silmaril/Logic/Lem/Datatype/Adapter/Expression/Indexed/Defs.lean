module

public import Silmaril.Logic.Lem.Elaboration.Shape.Pattern

/-! # The full source arrow of a sized constructor

An expected nominal result fixes the lengths. The ordinary type
parameters may themselves have ambiguous tuple grouping.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration
variable {n : Nat}

def resultType : Ty n → Ty n
  | .arr _ r => resultType r
  | a => a

def argumentTypes : Ty n → List (Ty n)
  | .arr a r => a :: argumentTypes r
  | _ => []

theorem resultType_foldr (ds : List (Ty n)) (out : Ty n) :
    resultType (ds.foldr Ty.arr out) = resultType out := by
  induction ds <;> simp [resultType, *]

theorem argumentTypes_foldr (ds : List (Ty n)) (out : Ty n) :
    argumentTypes (ds.foldr Ty.arr out) = ds ++ argumentTypes out := by
  induction ds <;> simp [argumentTypes, *]

def spine : Surface.ExprNode → Option (Surface.Path × Nat)
  | .ident p => some (p, 0)
  | .app ⟨_, f⟩ _ => (spine f).map fun (p, k) => (p, k+1)
  | .paren ⟨_, f⟩ | .block ⟨_, f⟩ => spine f
  | _ => none

/-- Value and constructor resolution agree, with no ordinary entry.
The family profile is checked by the shared constructor reader. -/
structure IndexedName (w : World) (ns : Namespace) (p : Surface.Path) (k : Elaboration.Key) : Prop where
  resolves : ns.Resolves (components p) k
  constructor : ns.constructorAt (components p) = some k
  exclusive : w.lookup k = none

def indexedName? (w : World) (ns : Namespace) (p : Surface.Path) :
    Option {k // IndexedName w ns p k} := do
  let k ← (ns.resolve p.root.span (components p)).toOption
  if ok : ns.constructorAt (components p) = some k.val ∧ w.lookup k.val = none then
    return ⟨k.val, k.property, ok.1, ok.2⟩
  else none

/-- Use the entire remaining arrow for a partial application. Both
the prefix and the current operand will be rechecked at their keys. -/
def indexedArrow (w : World) (ns : Namespace) (ls : List String) (fn : Surface.ExprNode)
    (remaining : Ty n) : Option (Ty n × Ty n) := do
  let (p, applied) ← spine fn
  guard (!(ls.contains p.root.val))
  let _ ← indexedName? w ns p
  let out := resultType remaining
  let ds ← Pattern.Linker.Keys.domains w ns p out (applied + 1 + (argumentTypes remaining).length)
  let d :: rest := ds.val.drop applied | none
  let b := rest.foldr Ty.arr out
  guard (remaining == b)
  return (d, b)

end Silmaril.Logic.Lem.Datatype.Adapter

module

public import Silmaril.Logic.HOL4.FromLem.Defs

/-! # Computable names for the mathematical HOL4 vocabulary -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Family.Generated

/-- Length-prefix each component, including empty components.
The length counts Unicode characters. -/
def fields : List String → List Char
  | [] => []
  | s :: ss => List.replicate s.toList.length 'x' ++ 'z' :: (s.toList ++ fields ss)

/-- Recover the first component and leave the remaining input intact. -/
def split (xs : List Char) : String × List Char :=
  let n := (xs.takeWhile (· == 'x')).length
  let tail := xs.drop (n + 1)
  (String.ofList (tail.take n), tail.drop n)

def profile (x : Nominal) : List String :=
  x.1.arity.repr :: x.1.numArity.repr :: x.1.name ::
    (List.ofFn (fun i => (x.2 i).repr) ++ x.1.modulePath)

def key (x : Nominal) : QName := ⟨"LemTypes", String.ofList (fields (profile x))⟩

/-- An ambient signature. Only the reserved theory names and three
fixed operators are occupied. No native library is imported. -/
def ops : TypeOps := fun q =>
  if q.thy = "LemTypes" then (split q.name.toList).1.toNat?
  else if q.thy = "LemParameters" ∨ q = ⟨"num", "num"⟩ then some 0
  else if q = ⟨"list", "list"⟩ then some 1
  else if q = ⟨"pair", "prod"⟩ then some 2
  else none

end Silmaril.Logic.HOL4.FromLem.Family.Generated

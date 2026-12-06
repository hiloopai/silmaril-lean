module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LiveSilent.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Run.Defs

/-! # Register layouts that differ by a permutation

Attaching live-out reads can reorder the versioner's register support. A
selected register read at an early exit may move ahead of registers that the
source reads first. The source then has its own layout `regsS`, and the
live-out table has the layout `regs`. Both have the same names and types,
in different orders (`regsS.Perm regs`).

**Explicit packet permutations.**
- `permIdx L L' h i`: the position in `L'` of the `i`-th declared register of
  `L`, with its name and type. For two duplicate-free layouts that are
  permutations of each other, `permIdx L L'` and `permIdx L' L` are mutually
  inverse.
- `permEnv L L' h ρ`: an entry packet (a typed valuation of the inputs) in
  layout `L`, read in layout `L'`. Slot `j` of the result is slot
  `permIdx L' L _ j` of `ρ`, cast along the equal declared type.

**Matching stores** (`StoreMatches L ρ store`): every input slot of `ρ`
holds, by name, the value of the store at that input. This is the matching
condition of every compiled-validity iff so far.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

variable {V : Type 1} [DecidableEq V] {α Φ : Type} [DecidableEq α] [HasTy Φ (Ty α)]

/-- **The position in `L'` of the `i`-th register of `L`**, with its name
and declared type. -/
def permIdx (L L' : List (V × Ty α)) (h : ∀ x ∈ L, x ∈ L') (i : Fin (L.map Prod.fst).length) :
    Fin (L'.map Prod.fst).length :=
  ⟨L'.idxOf (L[i.val]'(by simpa using i.isLt)),
    by simpa using List.idxOf_lt_length_of_mem (h _ (List.getElem_mem _))⟩

/-- `permIdx` keeps the declared type. -/
theorem permIdx_ty (L L' : List (V × Ty α)) (h : ∀ x ∈ L, x ∈ L') (i : Fin (L.map Prod.fst).length) :
    (regsβ L').get (permIdx L L' h i) = (regsβ L).get i := by
  simp [regsβ, permIdx, List.getElem_idxOf]

/-- **An entry packet in layout `L`, read in layout `L'`.** -/
def permEnv (L L' : List (V × Ty α)) (h : ∀ x ∈ L', x ∈ L) (ρ : BoundEnv (CVal α Φ) (regsβ L)) :
    BoundEnv (CVal α Φ) (regsβ L') :=
  fun j => cast (congrArg (CVal α Φ) (permIdx_ty L' L h j)) (ρ (permIdx L' L h j))

/-- **A store matches an entry packet**: by name, at every input. -/
def StoreMatches (L : List (V × Ty α)) (ρ : BoundEnv (CVal α Φ) (regsβ L))
    (store : V → Value (ULift.{1} (RAtom α Φ))) : Prop :=
  ∀ i : Fin (L.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (L.map Prod.fst)[i]

end Silmaril.Isotope.Bridge.NamedFlat

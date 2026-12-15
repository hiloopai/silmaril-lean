module

public import Silmaril.SSA.MLIRSSA.Defs
public import Silmaril.SSA.IndexedProducts.Values

/-! Total interpretations of the packed MLIR primitives. -/

@[expose] public section

namespace Silmaril.MLIRSSA

open MLIR.Institution CategoryTheory SSA.IndexedProducts

/-- An independent binary interpretation. All functions on the packed profiles are allowed. -/
structure BinaryModel (S : Signature false) where
  carrier : S.Ty → Type
  op : (o : Symbol S) → BProd (carrier ∘ o.profile.operand) → BProd (carrier ∘ o.profile.result)

namespace BinaryModel

variable {S T : Signature false}

def ofIndexed (M : Model S) : BinaryModel S where
  carrier := M.carrier
  op o x := prodEquiv _ (M.op o.op ((prodEquiv _).symm x) (fun r => Fin.elim0 r))

def indexed (M : BinaryModel S) : Model S where
  carrier := M.carrier
  op o x _ := (prodEquiv _).symm (M.op ⟨o⟩ (prodEquiv _ x))

def reduct (f : S ⟶ T) (M : BinaryModel T) : BinaryModel S where
  carrier := M.carrier ∘ f.sort
  op o := M.op ⟨f.symbol o.op⟩

end BinaryModel

end Silmaril.MLIRSSA

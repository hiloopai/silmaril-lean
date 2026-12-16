module

public import Init.Data.List.FinRange

/-! # Code tables indexed by declaration order -/

@[expose] public section
namespace Silmaril.CUnion

variable {n : Nat}

/-- The order of constructors determines indices. Numeric codes can be sparse. -/
structure Tags (κ : Type) (n : Nat) where
  value : Fin n → κ
  injective : Function.Injective value

def Tags.ofList {κ : Type} (xs : List κ) (h : xs.Nodup) : Tags κ xs.length :=
  ⟨xs.get, fun _ _ eq => Fin.ext (h.getElem_inj.mp eq)⟩

def Tags.index? {κ : Type} [DecidableEq κ] (t : Tags κ n) (code : κ) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (t.value i = code)

end Silmaril.CUnion

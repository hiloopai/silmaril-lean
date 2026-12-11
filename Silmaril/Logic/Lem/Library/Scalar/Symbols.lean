module

public import Silmaril.Logic.Lem.Library.Scalar.Defs

/-! # Equality of typed scalar literals and primitive symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Scalar
open Core

/-- Match constructor payloads at independent indices. In particular two
externals can have the same type without naming the same operation. -/
def Sym.same? : {s t : Scheme} → (x : Sym s) → (y : Sym t) → Option (PLift (HEq x y))
  | _, _, .unit, .unit | _, _, .charCode, .charCode | _, _, .failwith, .failwith => some ⟨.rfl⟩
  | _, _, .bit a, .bit b => if h : a = b then some ⟨by cases h; rfl⟩ else none
  | _, _, .char a, .char b => if h : a = b then some ⟨by cases h; rfl⟩ else none
  | _, _, .string a, .string b => if h : a = b then some ⟨by cases h; rfl⟩ else none
  | _, _, .numeral a, .numeral b => if h : a = b then some ⟨by cases h; rfl⟩ else none
  | _, _, .external a, .external b => if h : a = b then some ⟨by cases h; rfl⟩ else none
  | _, _, _, _ => none

def symbolEq : fragment.SymbolEq := fun _ x y =>
  (Sym.same? x y).map fun h => ⟨eq_of_heq h.down⟩

theorem symbolEq_iff (s) (x y : Sym s) : (symbolEq s x y).isSome ↔ x = y := by
  constructor
  · exact fun h => ((symbolEq s x y).get h).down
  · rintro rfl; cases x <;> simp [symbolEq, Sym.same?]

end Silmaril.Logic.Lem.Library.Scalar

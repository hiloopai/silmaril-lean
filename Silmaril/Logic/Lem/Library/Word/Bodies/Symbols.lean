module

public import Silmaril.Logic.Lem.Library.Adapter.Defs
public import Silmaril.Logic.Lem.Datatype.Operators.Identity.Thms

/-! # Positive identity checks for the symbols used by the Boolean list and Word bodies -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core

private def scalar? : {a b : Scheme} → (x : Scalar.Sym a) → (y : Scalar.Sym b) → Option (PLift (HEq x y))
  | _, _, .external x, .external y => if h : x = y then some ⟨by cases h; rfl⟩ else none
  | _, _, .numeral x, .numeral y => if h : x = y then some ⟨by cases h; rfl⟩ else none
  | _, _, _, _ => none

private def bool? : {a b : Scheme} → (x : Boolean.Sym a) → (y : Boolean.Sym b) → Option (PLift (HEq x y))
  | _, _, .op x, .op y => if h : x = y then some ⟨by cases h; rfl⟩ else none

def scalarIds : Scalar.fragment.SymbolEq :=
  fun _ x y => (scalar? x y).map fun e => ⟨eq_of_heq e.down⟩

def boolIds : Boolean.fragment.SymbolEq :=
  fun _ x y => (bool? x y).map fun e => ⟨eq_of_heq e.down⟩

def groupIds {H : Datatype.Header} (G : Datatype.Group H) : G.fragment.SymbolEq :=
  .ofDecidable (fun a => (inferInstance : DecidableEq (G.Sym a)))

end Silmaril.Logic.Lem.Library.Word.Bodies

module

public import Silmaril.Logic.Lem.Reconstruction.Language.Terms

/-! # The empty symbol table and unused primitive inputs -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration

theorem Qualified.noSlot {vs : List (Key × Scheme)} {ts : List (String × Scheme)}
    {fs : List (String × Numeric.Source.Signature)} {s : Scheme}
    (z : Qualified.Slot {values := vs, tokens := ts, tokenFamilies := fs} s) : False := by
  cases z <;> contradiction

def Symbols.empty (w : World) (ts : List (String × Scheme) := [])
    (fs : List (String × Numeric.Source.Signature) := []) : Symbols {tokens := ts, tokenFamilies := fs} w where
  plain _ z := nomatch z.property
  found h := nomatch h
  qualified _ z := (Qualified.noSlot z).elim
  fits _ z := (Qualified.noSlot z).elim

/-- Every type carrier has a point. These inputs witness nonemptiness
when the derivation uses none of the primitive observations. No laws
of the foreign symbols, constructors, numerals or vectors are implied. -/
def Inputs.unused (D : TypeModel) : Inputs D where
  tokens _ s δ := (@Ty.denote _ D δ s.body).point
  ops δ :=
    let val := fun a => (@Ty.denote _ D δ a).point
    {records := fun _ _ => val _
     patterns :=
       {unit := val _
        bit := fun _ => val _
        char := fun _ => val _
        string := fun _ => val _
        numeral := fun _ => val _
        natural := fun _ => val _
        int := fun _ => val _
        integer := fun _ => val _
        constant := fun _ a => val a
        make := fun _ a _ _ => val a
        field := fun _ _ b _ => val b
        vector := fun _ _ _ => val _
        get := fun a _ _ _ => val a}}

end Silmaril.Logic.Lem.Reconstruction.Language

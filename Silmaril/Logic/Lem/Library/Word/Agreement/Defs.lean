module

public import Silmaril.Logic.Lem.Library.Word.Symbols

/-! # A width condition for comparing whole machine operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word
open Core

/-- With unrestricted endpoints, extraction and update have a special
one-bit case. Catalogue membership is checked separately. -/
def Symbol.FieldBound (P : Profile) : (e : Symbol) → TyEnv e.scheme.arity → Prop
  | .extract, δ | .update, δ => P.width (δ (0 : Fin 2)) = 1
  | _, _ => True

end Silmaril.Logic.Lem.Library.Word

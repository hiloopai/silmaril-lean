module

public import Silmaril.Logic.Lem.Elaboration.Unavailable.Defs
public import Silmaril.Logic.Lem.Sugar.Sets.Defs

/-! # Type-only migration names from Lem 3802cb0, library/transform.lem -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Transform
open Core Elaboration

/-- tc has only a Lem printer. The other seven declarations have neither
a body nor a printer. Preserve their types without publishing any constants. -/
def unavailable? (t : Surface.Target) (k : Key) : Option Scheme := do
  guard (t == .hol || t == .isabelle)
  match k with
  | ["Transform", "tc"] =>
    let pairs := Sugar.Sets.ty (.prod (.param 0) (.param 0) : Ty 1)
    return ⟨1, .arr pairs pairs⟩
  | ["Transform", "lnot"] => return ⟨0, .arr .nat .nat⟩
  | ["Transform", name] =>
    guard (["land", "lor", "lxor", "lsl", "lsr", "asr"].contains name)
    return ⟨0, .arr .nat (.arr .nat .nat)⟩
  | _ => none

end Silmaril.Logic.Lem.Library.Transform

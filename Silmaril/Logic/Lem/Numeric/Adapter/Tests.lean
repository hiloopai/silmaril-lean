module

import Silmaril.Logic.Lem.Numeric.Adapter.Defs
meta import Silmaril.Logic.Lem.Numeric.Adapter.Defs
import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs
import Silmaril.Logic.Lem.Numeric.Tests
meta import Silmaril.Logic.Lem.Numeric.Tests

/-! # Parsed Lem files in the standard numeric development -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Tests

open Elaboration (Sources Check Key linkSourcesWith)

private abbrev D := Core.TypeModel.unit

private def run (src : Sources) (target : Surface.Target := .hol) : Check (List (Key × Bool)) :=
  (linkSourcesWith (rules target D) (Vector.types D) (adapter target D).hooks src).map fun b =>
    b.development.claims.map fun c => (c.key, c.run)

private def single (src : String) := run [("test.lem", src)]

private def rejects (src why : String) := match single src with
  | .error d => d.message.contains why
  | .ok _ => false

private def direct := "let v = [|false;true;false|]
  assert center : (v.[1 .. 2]).[0]
  assert first : v.[0]"

#guard (single direct).toOption == some [(["Test", "center"], true), (["Test", "first"], false)]
#guard rejects "let v = [|true|].[1]" "outside"
#guard rejects "let v = [|true|].[1 .. 0]" "slice"
#guard rejects "let v = [|true|].[0 .. 2]" "slice"
#guard rejects "let v = [|true;#1|]" "mismatch"
#guard rejects "let x = true.[0]" "vector"

private def fixed := "val at [`other`] : vector bool (1 + 1) -> bool
  let at (v : vector bool 2) = v.[1]
  let identity (x : vector bool 2) = (x : vector bool 2)
  assert q : other (identity [|false;true|])
  val empty : vector bit 0 let empty = [||]"

#guard (single fixed).toOption == some [(["Test", "q"], true)]
#guard rejects "val x : vector bool 2 let x = [|true|]" "mismatch"
#guard rejects "val x : vector bool 2" "no active definition"

-- Coincident carriers and identical unqualified spellings cannot
-- authorize a conversion across module boundaries.
private def box (moduleName : String) : Core.TypeCtor := ⟨[moduleName], "box", 1, 1⟩

private def boxScheme : Scheme 1 1 :=
  ⟨[.le (.lit 1) (.var 0)], .named (box "A") (fun _ => .var 0)
    (fun _ => .vector (.param 0) (.var 0))⟩

private def boxCall (moduleName : String) (w₁ w₂ : Nat) : Option (Core.Ty 0 × Nat) := do
  let actual : Ty 0 0 := .named (box moduleName) (fun _ => .lit w₁) (fun _ => .vector .bool (.lit w₂))
  let m ← (select boxScheme [] [(boxScheme.body, actual)] default).toOption
  return ((m.types 0).erase Fin.elim0, (m.sizes 0).eval Fin.elim0)

#guard boxCall "A" 3 3 == some (.bool, 3)
#guard (boxCall "A" 3 2).isNone
#guard (boxCall "A" 0 0).isNone
#guard (boxCall "B" 3 3).isNone

-- The other component supplies the string literals. Evaluate the vector
-- elements in the combined designated runtime after a later ordinary definition.
private def scalarCase : Option (List UInt8) := do
  let base := Vector.types D
  let model := Library.Scalar.types base
  let hooks := ((adapterAt .hol model (Vector.types_eq model rfl rfl)).combine
    (Library.Adapter.adapter .hol base) rfl).hooks
  let src := "val v : vector string 2 let v = [|\"A\";\"B\"|] let x = v.[1]"
  let .ok d := linkSourcesWith _ _ hooks [("str.lem", src)] | none
  let b := d.development
  let x ← (b.exported ⟨⟨default,"Str"⟩,[⟨default,"x"⟩]⟩ Library.Scalar.string).toOption
  return @Core.Term.value _ model _ _ (b.world.runtimeAt b.files.extension.types_eq) x.term Fin.elim0

#guard scalarCase == some [66]

end Silmaril.Logic.Lem.Numeric.Adapter.Tests

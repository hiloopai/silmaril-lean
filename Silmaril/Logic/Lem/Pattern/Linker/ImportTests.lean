module

import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Pattern.Linker.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Share the actual scalar unit in expressions and pattern coverage across files -/

namespace Silmaril.Logic.Lem.Pattern.Linker.Tests

open Core Elaboration Library

local instance scalarTypes : TypeModel := Scalar.types .unit

private def supply {t : Surface.Target} {r : Rules}
    (i : Component (Library.Adapter.rules t .unit) r scalarTypes) (w : World)
    (hr : w.rules = some r) (hd : w.types = scalarTypes) : ImportAt w.frame (Scalar.model .unit) :=
  let lib : Library.Adapter.Imports .unit w hd :=
    includeThrough (i.includes hr hd) (Library.Adapter.ownBasis t .unit)
  ⟨hd, lib.scalar⟩

private def unitConstant {n : Nat} {F : Fragment} {M : Model F} (i : Includes M (Scalar.model .unit)) :
    Constant M (Scalar.unit : Ty n) where
  value := Scalar.litUnit.map i.hom
  test _ := .bool true
  law _ _ _ := ⟨fun _ => Subsingleton.elim (α := Unit) _ _, fun _ => rfl⟩
  route? := some ⟨[], [], fun _ x _ => ⟨x, ⟨Subsingleton.elim (α := Unit) _ _, rfl⟩, fun _ => rfl⟩⟩

private def profile : Profile :=
  Profile.on (Scalar.model .unit) inferInstance fun i _ _ R =>
    { R with constant? := fun lit ty =>
      if h : ty = Scalar.unit then
        match lit with
        | .unit => some (h.symm ▸ unitConstant i)
        | _ => none
      else R.constant? lit ty }

private def imported (target : Surface.Target) : Bool := Id.run do
  let units := attach (Library.Adapter.adapter target .unit) profile supply
  let .ok d := linkSourcesWith _ _ units.hooks [
    ("base.lem", "let ((), b) = ((), true) val yes : unit -> bool let yes () = b"),
    ("use.lem", "import Base assert p : match () with () -> Base.yes () end")] | return false
  let w := d.development.world
  let some saved := w.frame.bodyAt ["Base", "b"] | return false
  if eq : saved.scheme = ⟨0, .bool⟩ then
    let body : Body w.frag ⟨0, .bool⟩ := eq ▸ saved.term
    return d.development.claims.map Claim.run == [true] &&
      @Term.value _ w.types _ _ w.runtime body Fin.elim0
  else return false

#guard imported .hol && imported .isabelle

end Silmaril.Logic.Lem.Pattern.Linker.Tests

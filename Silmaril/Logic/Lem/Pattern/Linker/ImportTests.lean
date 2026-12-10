module

import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Logic.Lem.Library.Scalar.Thms
meta import Silmaril.Logic.Lem.Pattern.Linker.Defs
meta import Silmaril.Logic.Lem.Library.Scalar.Thms

/-! # Share the actual scalar unit in expressions and pattern coverage across files -/

namespace Silmaril.Logic.Lem.Pattern.Linker.Tests

open Core Elaboration Library

local instance scalarTypes : TypeModel := Scalar.types .unit

private def units : Rules where
  target := .hol
  basis := Basis.on (Scalar.model .unit)
  expression f _ _ _ Γ e a t := ∃ lib : ImportAt f (Scalar.model .unit),
    e = .lit .unit ∧ a = Scalar.unit ∧ HEq t ((Scalar.litUnit (Γ := Γ)).map lib.symbols.hom)

private def supply {r : Rules} (i : Component units r scalarTypes) (w : World)
    (hr : w.rules = some r) (hd : w.types = scalarTypes) : ImportAt w.frame (Scalar.model .unit) :=
  ⟨hd, includeThrough (i.includes hr hd) (Basis.onSelf (Scalar.model .unit))⟩

private def literals : Adapter units scalarTypes := fun _ i => {
  expression w hr hd ns ps _ ls Γ e _ :=
    match e with
    | ⟨_, .lit .unit⟩ =>
      let lib := supply i w hr hd
      let t := (Scalar.litUnit (Γ := Γ)).map lib.symbols.hom
      let rule : units.expression w.frame ns ps ls Γ (.lit .unit) Scalar.unit t :=
        ⟨lib, rfl, rfl, HEq.rfl⟩
      some (.ok ⟨_, Checked.adapt t hr (i.rules.2.1 _ _ _ _ _ _ _ _ rule)⟩)
    | _ => none }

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

private def withUnits := (attach literals profile supply).hooks

#guard match linkSourcesWith _ _ withUnits [
    ("base.lem", "let ((), b) = ((), true) val yes : unit -> bool let yes () = b"),
    ("use.lem", "import Base assert p : match () with () -> Base.yes () end")] with
  | .ok d => d.development.claims.map Claim.run == [true]
  | .error _ => false

end Silmaril.Logic.Lem.Pattern.Linker.Tests

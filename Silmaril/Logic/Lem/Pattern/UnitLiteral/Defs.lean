module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Library.Scalar.Defs

/-! # The singleton pattern on the imported scalar unit carrier -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.UnitLiteral
open Core Elaboration Library

variable {base : TypeModel} {f : Frame} {obs : @Observations f.types} {n : Nat}
  (s : Linker.ImportAt f (Scalar.model base))

include s in
theorem subsingleton (δ : TyEnv n) : Subsingleton (@Val _ f.types δ Scalar.unit) := by
  rw [s.types]
  exact inferInstanceAs (Subsingleton Unit)

/-- Use the imported unit value. Its whole carrier is one coverage cell. -/
def constantAt : @Constant f.types obs _ n f.runtime Scalar.unit :=
  letI := f.types
  letI := obs
  { value := Scalar.litUnit.map (@Includes.hom (Scalar.types base) _ _ _ _ s.symbols)
    test _ := .bool true
    law δ _ _ := ⟨fun _ => (subsingleton s δ).elim _ _, fun _ => rfl⟩
    route? := some ⟨[], [], fun δ x _ => ⟨x, ⟨(subsingleton s δ).elim _ _, rfl⟩, fun _ => rfl⟩⟩ }

/-- Commit on the unit token, including when its expected type is wrong. -/
def extend (r : @Resolver f.types obs _ f.runtime n) : @Resolver f.types obs _ f.runtime n :=
  letI := f.types
  letI := obs
  { r with constant? := fun lit t =>
    match lit with
    | .unit => if h : Scalar.unit = t then some (h ▸ constantAt s) else none
    | _ => r.constant? lit t }

end Silmaril.Logic.Lem.Pattern.UnitLiteral

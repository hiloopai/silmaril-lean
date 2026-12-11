module

public import Silmaril.Logic.Lem.Library.Word.Mixed.Standard.Thms

/-! # Observing the resolved mixed-width Standard clients -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Mixed
open Core CrossTarget Elaboration

abbrev CastValue {t} (d : Standard.Linked t sources) (wide sign : Bool) :=
  Shallow.Value d.development ["Client", name wide sign] (scheme wide)

/-- Equality of the resolved function and both native observations after
transport back to the source carriers. -/
def CastMeaning {t} (d : Standard.Linked t sources) (wide sign : Bool) (x : CastValue d wide sign) : Prop :=
  letI := d.prepared.types
  let a := d.development
  let M := a.world.runtimeAt a.files.extension.types_eq
  let r : Ref a.world.frag 0 := ⟨scheme wide, x.symbol, Ty.param⟩
  HEq (x.apply Fin.elim0) (operation wide sign) ∧
    (∀ V, HEq (HOL4.FromLem.Family.read V (.global r) (name wide sign) M Fin.elim0) (operation wide sign)) ∧
    HEq ((ToIsabelle.nativeEquiv d.prepared.types Fin.elim0 _).symm
      (ToIsabelle.value (ToIsabelle.encodeTable M) (.global r) Fin.elim0)) (operation wide sign)

/-- The four definitions, excluding the foreign field operations. -/
def castKeys (k : Key) := ∃ wide sign, k = ["Client", name wide sign]
/-- The resolved clients together with all portable word operations
installed by the same development. -/
abbrev castFragment (d : CrossTarget.Linked sources) :=
  dependencies (world d.hol) (world d.isa) (fun k => castKeys k ∨ Agreement.keys d k)

end Silmaril.Logic.Lem.Library.Word.Mixed

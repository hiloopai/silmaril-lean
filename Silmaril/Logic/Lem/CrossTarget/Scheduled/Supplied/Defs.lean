module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Library.Thms
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Thms
public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled
open Core Elaboration Library.Collections
variable {t : Surface.Target} {D : TypeModel} {r : Rules}

/-- Specifications follow Standard or the collection rule, preserving
every entry except the explicitly parameterized ordered enumeration.
The other declaration and expression rules need not coincide. -/
def SpecPolicy (p : Standard.Prepared t) (r : Rules) : Prop :=
  ∀ {s : Scope} {l x ascii ty} {pub : Publication} {w v : Frame},
    (r.declaration w s ⟨l, .spec x ascii ty⟩ pub v ∨
      ∃ cs, r.declarationStep w s ⟨l, .spec x ascii ty⟩ pub v cs) →
    (p.rules.declaration w s ⟨l, .spec x ascii ty⟩ pub v ∨
      ∃ cs, p.rules.declarationStep w s ⟨l, .spec x ascii ty⟩ pub v cs) ∨
    ∃ lib : Supply p.types, (∀ o ≠ .ordered, lib o = p.collections o) ∧
      Declaration lib t w s ⟨l, .spec x ascii ty⟩ pub v

theorem SpecPolicy.standard (p : Standard.Prepared t) : SpecPolicy p p.rules :=
  fun h => .inl h

end Silmaril.Logic.Lem.CrossTarget.Scheduled

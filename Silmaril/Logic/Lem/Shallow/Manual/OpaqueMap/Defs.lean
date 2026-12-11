module

public import Silmaril.Logic.Lem.Elaboration.Opaque.Defs
public import Silmaril.Logic.Lem.Standard.Carriers
public import Silmaril.Logic.Lem.Library.Collections.Adapter.Defs

/-! # An explicit client interpretation for Lem manual display 43 -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap
open Core Elaboration Library.Collections

abbrev head : TypeCtor := ⟨["Display43"], "map", 2, 0⟩

/-- Use partial functions, including those with infinite domain. The
nominal identity differs from Map.map. Neither printer is interpreted. -/
def client : Opaque.Client := ⟨head, mapMeaning, mapToken⟩

@[instance_reducible] def initial := Standard.base ⟨none, none⟩

def link (t : Surface.Target) := Opaque.link client t initial Standard.fixed

end Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap

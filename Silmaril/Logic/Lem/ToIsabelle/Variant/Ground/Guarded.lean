module

public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Guard
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Saved
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Register the nominal observations used by the saved Vine reader -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved
open Datatype.Indexed.Ground.Client
open Programs (grp rise load)
open scoped Shallow
set_option maxRecDepth 30000
attribute [local irreducible] d Variant.Indexed.Example.d before after checked Variant.Indexed.Example.g

variable {i : plan.header.Index} (c : grp.Tag i)

def tag : Rule := Standard.Variant.Indexed.Ground.tagBinding checked i c before after indexed regular agree

def payload (a : T) (ok : Programs.arg c = a.types (object same Programs.S Programs.R)) : Guard.Selector sw tw ids :=
  Standard.Variant.Indexed.Ground.payloadBinding checked i c before after indexed regular agree
    (fun _ => a) (fieldAt c a ok)

def riseField := payload rise (.prod .bool child) Programs.riseType
def loadField := payload load (.prod .bool .bool) Programs.loadType

def patterns : Guard.Rules sw tw ids :=
  ⟨lib, reg, [tag rise, tag load, Binding.snd ids lib reg .bool child, Binding.snd ids lib reg .bool .bool],
    [riseField, loadField]⟩

def read? := checkSavedWith? ids patterns.translate? ["Client", "read"] (.arr root .bool)

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved

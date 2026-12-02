module

public import Silmaril.Logic.ACL2.Standard.FixedWidth.Defs
public import Silmaril.Logic.ACL2.Standard.Pure.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize

open Standard Object

def selectName : Name := ⟨"X86ISA", "SELECT-ADDRESS-SIZE$INLINE"⟩

def segmentAttributeKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "SEG-HIDDEN-ATTR"⟩).get (by decide))

/-- The generated indexed accessor uses the supplied object directly as the XR index. -/
def segmentAttribute (index state : Object) : Object :=
  Status.persistentRead segmentAttributeKey index state

def descriptorD (attributes : Object) : Object := fixedWidthProjection 16 1 10 attributes

/-- The logical selector returns a width in bytes. ACL2 IF tests only for NIL. -/
def select (mode override state : Object) : Object :=
  if mode.eql (integer 0) = nil then
    let d := descriptorD (segmentAttribute (integer 1) state)
    if d.equal (integer 1) = nil then
      if override = nil then integer 2 else integer 4
    else
      if override = nil then integer 4 else integer 2
  else
    if override = nil then integer 8 else integer 4

end Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize

-- Generated from the checked foundation projection in corpus/acl2/x86-logical-schema.
module

public import Silmaril.Logic.ACL2.Standard.FixedLayout.Schema.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Schema.Source

open Standard

def appViewPosition : Nat := 4
def appViewSlot : FixedLayout.Schema.Slot := .boolean true

def appViewRead (state : Object) : Object :=
  (Object.integer appViewPosition).mvNth state

def appViewWrite (value state : Object) : Object :=
  Object.updateNth (Object.integer appViewPosition) value state

def appViewPredicate (value : Object) : Object :=
  if value.equal Object.truth = Object.nil then value.equal Object.nil else Object.truth

end Silmaril.Logic.ACL2.X86Schema.Source

module

public import Silmaril.Machine.Region.Defs
public import Silmaril.Machine.Region.X86.CFG.Thms
public import Silmaril.Semantics.FunctionBag.Defs

@[expose] public section
namespace Silmaril.Machine.FunctionBag

open Silmaril.Semantics.FunctionBag

variable {ABI Effect : Type}

/-- Section indices are local to an object, including in residual extents. -/
structure ResidualExtent where
  owner : Nat
  extent : Region.Segment

/-- A byte-coordinate inventory backed by independently checked object mappings.
Gaps and unassigned extents stay in the residual inventory. -/
abbrev ExtentBag (s : Shape ABI Effect) := Bag s Region.Segment ResidualExtent

/-- Each body has the existing local direct-transfer CFG syntax certificate.
This slice of the decoder rejects calls and returns. -/
abbrev CheckedX86Bag (s : Shape ABI Effect) := Bag s Region.X86.CFG.Certified ResidualExtent

/-- IR bodies and any untranslated residual are supplied by the client. -/
abbrev IRBag (s : Shape ABI Effect) (Program : Type) := Bag s Program ResidualExtent

end Silmaril.Machine.FunctionBag

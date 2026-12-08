module

public import Silmaril.Machine.BNIL.VeIRGraph
public import Silmaril.Machine.BNIL.VeIRBoot
public import Silmaril.Machine.BNIL.VeIRFlow
public import Silmaril.Machine.BNIL.VeIRScope

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

def invokeExit (c : Config) (i : Nat) (call : Invocation) : Exit :=
  let a := rootSite c i call
  .jump (enter a.base (a.fn c) (call.args.map (.lit VeIRCore.w64 ·))) (a.first c)

def graph (c : Config) : Graph :=
  [("boot", .jump (boot c) (invokeLabel 0)),
    ("trap", trapped c), (invokeLabel c.calls.length, finish c)] ++
  c.calls.zipIdx.map (fun (call, i) => (invokeLabel i, invokeExit c i call)) ++
  (sites c).flatMap (siteGraph c)

/-- Validate the source and finite, acyclic expansion before constructing the
    typed LLVM graph. An arena element occupies eight bytes. -/
def translate (c : Config) : Except String VeIRCore.VeIRModule := do
  unless c.layout.valid do throw "invalid VeIR memory layout"
  unless c.calls.length < 2^55 && c.size < 2^60 do
    throw "VeIR arena or invocation count exceeds the encoding limits"
  c.p.validate
  unless checkSites c do throw "invalid VeIR call, cycle or frame layout"
  assemble c.size c.output "boot" (graph c)

end Silmaril.Machine.BNIL.VeIR.Plan

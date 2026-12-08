module

public import Silmaril.Machine.BNIL.VeIRSite

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

/-- Both successors of a branch and all loop bodies are translated once per
    static activation. Only calls create additional activations. -/
def children (c : Config) (a : Site) : List Site :=
  (a.fn c).blocks.toList.flatMap fun b =>
    (b.body.zipIdx.filterMap fun
      | (.call dst target _, ix) => some (a.call c b.label ix dst target)
      | _ => none) ++
    (match b.term with
      | .tailCall target _ => [a.tail c b.label target]
      | _ => [])

/-- Keep the offending site at a cycle or depth boundary so that validation
    rejects it, without expanding its descendants. -/
def expand (c : Config) : Nat → Site → List Site
  | 0, a => [a]
  | fuel + 1, a =>
    a :: (if a.id ∈ a.ancestors then [] else (children c a).flatMap (expand c fuel))

def sites (c : Config) : List Site :=
  c.calls.zipIdx.flatMap fun (call, i) => expand c c.p.functions.size (rootSite c i call)

/-- Each active slice fits the arena and is disjoint from the wire prefix.
    Empty slices are permitted for functions without locals. -/
def checkSite (c : Config) (a : Site) : Bool :=
  decide (a.id < c.p.functions.size ∧ a.id ∉ a.ancestors ∧
    a.ancestors.length < c.p.functions.size ∧ c.output ≤ a.base ∧
    a.base + 2 * (a.fn c).locals ≤ c.size)

/-- Check the finite structural call expansion and the external argument
    counts. Internal call signatures are checked by `Program.validate`. -/
def checkSites (c : Config) : Bool :=
  (sites c).all (checkSite c) &&
    c.calls.zipIdx.all fun (call, i) =>
      ((rootSite c i call).fn c).params.length == call.args.length

end Silmaril.Machine.BNIL.VeIR.Plan

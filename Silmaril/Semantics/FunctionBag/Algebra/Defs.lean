module

public import Silmaril.Semantics.FunctionBag.Atomic.Defs

/-! Fixed-cut body relations and ambient API observation for function bags. -/

@[expose] public section

namespace Silmaril.Semantics.FunctionBag

variable {ABI Effect B R C Q : Type} {s t : Shape ABI Effect}

/-- Lift one relation per function at a shared cut. The residual lists have
their own relation. This checks body pairs without assigning execution semantics. -/
def Bag.Rel.pointwise (s : Shape ABI Effect) (rows : FunctionId → SetRel B C)
    (residual : SetRel (List R) (List Q)) : Bag.Rel s s B R C Q :=
  {p | (∀ f, (p.1.body f, p.2.body f) ∈ rows f.val) ∧ (p.1.residual, p.2.residual) ∈ residual}

/-- Site-scoped ingress stays available. The selector governs ambient exports. -/
def Export.visible (keep : Export ABI Effect → Bool) (o : Export ABI Effect) : Bool :=
  o.cut.fromSite.isSome || keep o

/-- Observe a subset of the ambient API while retaining the internal dispatch,
open imports, all member IDs and the effect bound. A link plan that used an
ambient export still refers to its original cut. -/
def Shape.restrictAPI (s : Shape ABI Effect) (keep : Export ABI Effect → Bool) :
    Shape ABI Effect :=
  { s with exports := s.exports.filter (Export.visible keep) }

/-- Complete rows of the ambient exports omitted from the restricted cut. -/
def Shape.hiddenExports (s : Shape ABI Effect) (keep : Export ABI Effect → Bool) :
    List (Export ABI Effect) :=
  s.exports.filter fun o => !(o.visible keep)

def Bag.restrictAPI (bag : Bag s B R) (keep : Export ABI Effect → Bool) :
    Bag (s.restrictAPI keep) B R :=
  ⟨bag.body, bag.residual⟩

/-- Preservation of the selected exports by the original interface matching. -/
def Matching.APICompatible (m : Matching s t) (keep keep' : Export ABI Effect → Bool) : Prop :=
  ∀ o ∈ s.exports, o.visible keep → (m.rename.exportPort o).visible keep'

/-- The restricted matching reuses dispatch and boundary data. Only retention
of the renamed export requires evidence. -/
def Matching.restrictAPI (m : Matching s t) {keep keep' : Export ABI Effect → Bool}
    (compatible : m.APICompatible keep keep') : Matching (s.restrictAPI keep) (t.restrictAPI keep') where
  rename := m.rename
  members := m.members
  wires := m.wires
  imports := m.imports
  exports o h := List.mem_filter.mpr
    ⟨m.exports o (List.mem_filter.mp h).1, compatible o (List.mem_filter.mp h).1 (List.mem_filter.mp h).2⟩
  effects := m.effects

end Silmaril.Semantics.FunctionBag

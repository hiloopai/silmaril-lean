module

public import Silmaril.Semantics.FunctionBag.Defs
public import Silmaril.Semantics.Linking.Relational.Defs

/-! The FunctionBag adapter for the generic relational link algebra. -/

@[expose] public section
namespace Silmaril.Semantics.FunctionBag.LinkCollection

open Linking.Relational (BinaryLink)

variable {ABI Effect Place Body Residual : Type}

/-- Keep the shape index with the payload so that each flattening result can
serve as the input to another link over the same body and residual types. -/
abbrev PackedBag (ABI Effect Body Residual : Type) :=
  Σ s : Shape ABI Effect, Bag s Body Residual

/-- Collect sibling bodies by member lookup, and residual rows in input order.
The valid combined shape used by `binaryLinkOf` gives disjoint member IDs. -/
def appendBags {s t : Shape ABI Effect} (left : Bag s Body Residual)
    (right : Bag t Body Residual) : Bag (s.append t) Body Residual where
  body := fun ⟨id, member⟩ =>
    if inLeft : id ∈ s.members then left.body ⟨id, inLeft⟩
    else right.body ⟨id, (List.mem_append.mp member).resolve_left inLeft⟩
  residual := left.residual ++ right.residual

/-- Witness proposals at the appended cut of each ordered pair of inputs. -/
abbrev Proposals (policy : LinkPolicy ABI Effect Place) (Body Residual : Type) :=
  Linking.Relational.WitnessProposals fun (left right : PackedBag ABI Effect Body Residual) =>
    LinkWitness (left.1.append right.1) policy

/-- Project admitted witnessed links to their input/output graph. The combined
cut must be valid. Outputs use the landed `LinkWitness.flattenBag` operation. -/
def binaryLinkOf [DecidableEq ABI] [DecidableEq Effect] {policy : LinkPolicy ABI Effect Place}
    (proposals : Proposals policy Body Residual) : BinaryLink (PackedBag ABI Effect Body Residual) :=
  {p |
    let (left, right) := p.1
    (left.1.append right.1).Valid} ⊓
    Linking.Relational.ofWitnesses proposals fun left right w =>
      ⟨w.flatten, w.flattenBag (appendBags left.2 right.2)⟩

/-- Admit every witness at a valid combined cut. -/
def binaryLink [DecidableEq ABI] [DecidableEq Effect] (policy : LinkPolicy ABI Effect Place) :
    BinaryLink (PackedBag ABI Effect Body Residual) :=
  binaryLinkOf (⊤ : Proposals policy Body Residual)

/-- The complete lattice of output relations contained in the witnessed graph.
Subrelations can select arbitrary triples that already have a witness. -/
abbrev AdmissibleLinks [DecidableEq ABI] [DecidableEq Effect]
    (policy : LinkPolicy ABI Effect Place) (Body Residual : Type) :=
  Set.Iic (binaryLink policy : BinaryLink (PackedBag ABI Effect Body Residual))

end Silmaril.Semantics.FunctionBag.LinkCollection

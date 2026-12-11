module

public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Defs
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs

/-! # Primitive input obligations for a selected positive relation group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs
open Core Development
open Elaboration (World Extension)
open Reconstruction.Expression (Installed)

variable {w v : World} {s d p} (a : Evidence w v s d p)

/-- Finite derivations from the aligned source trees. Tests, heads
and recursive arguments use the candidate's preceding interpretation. -/
def facts {T : TypeModel} (M : Model a.prev.frag) (δ : TyEnv a.group.linked.ps.length) :
    Relations T a.group.linked.sig δ :=
  fun i => {xs | Silmaril.Semantics.SOS.Derives
    (Syntax.ground M δ (Installed.interpret M δ) a.reading.clauses) ⟨i, xs⟩}

/-- Standard literals and lists, exact least predicates, and one
carrier realization for *all* generated operations at all instances. -/
def specification : PrimitiveRelation a.prev.frag (Adapter.fragment a.group.linked) :=
  fun M Y =>
    letI := M.types
    Standard.Denotation.HasData a.prev M ∧ M.terms.reduct a.prev.lists = Lists.model ∧
    (∀ i δ, Y _ (.rel i) δ = characteristic (facts a M.terms δ) i) ∧
    ∀ h : generates a.group.members = true, ∃ C : Adapter.Carriers a.group.linked M.types,
      ∀ x δ, Adapter.Meaning a.group.linked C M.terms δ x (Y _ (.extra h x) δ)

/-- Test the old and new symbols in a single model along the
actual extension and the canonical names of this installation. -/
def realizes (f : Extension w v) (N : Interpretation v.frag) : Prop :=
  N.reduct (a.embed f) ∈ (primitives (specification a)).admitted

/-- At least one reading accounts for these very operand trees.
Every such reading must agree with the candidate model. -/
def meaning : Standard.Denotation.Whole.Meaning contract :=
  fun {w v f s d p} x N => law x ∧ ∀ a : Evidence w v s d p, x = a.installation f → realizes a f N

end Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs

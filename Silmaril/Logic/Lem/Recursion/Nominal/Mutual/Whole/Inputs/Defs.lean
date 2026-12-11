module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Read
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms

/-! # Nominal source equations at the inputs of a checked installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs
open Core Elaboration Standard.Denotation.Whole
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {w v : World} {p : Publication} {f : Extension w v} (g : Group P t f s d p)

/-- Interpret each original equation on candidate functions.
Only the preceding signature is available to the right-hand sides. -/
def Equations (M : @Model w.types w.frag) (B : @Model w.types g.layout.family.fragment) : Prop :=
  assigns g.heads M (g.source.meaningAt M) g.realization B

/-- The public slots of this installation must be the unique solution.
The preceding terms and public slots are two reducts of one candidate. -/
def Solves (N : Interpretation v.frag) : Prop :=
  letI := w.types
  ∃ M : Model v.frag, N = ⟨_, M⟩ ∧
    ∀ B, Equations g (M.reduct f.hom) B ↔ B = M.reduct g.hom

/-- Require existence and justify every group matching the chosen operands. -/
def meaning (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Meaning (contract P t) :=
  fun {_ _} {f} {s d pub} i N =>
    Matches P t i ∧ ∀ g : Group P t f s d pub, i = g.installation → Solves g N

def batchMeaning (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Meaning (profile P t).install :=
  Meaning.union (datatypeMeaning P) (meaning P t)

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs

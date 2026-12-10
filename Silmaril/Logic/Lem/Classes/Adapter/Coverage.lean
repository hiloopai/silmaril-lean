module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Source occurrences governed by the class adapter -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Elaboration (Frame World Rules Key Scope Publication Extension)

/-- Every class and instance, and every explicitly constrained signature,
requires class interpretation in a successful file. -/
inductive Required : Surface.DeclNode → Prop where
  | cls {flag n arg ms} : Required (.classDef flag n arg ms)
  | inst {flag q c arg ds} : Required (.instanceDef flag q c arg ds)
  | spec {x ascii ty} : Source.predicates ty ≠ [] → Required (.spec x ascii ty)

/-- Inclusion suffices to produce a shared derivation. Extracting one
from an arbitrary shared development additionally requires that no other
rule admits a conflicting interpretation of this particular node. -/
def Governed (r : Rules) (d : Surface.DeclNode) : Prop :=
  ∀ w s span p v,
    (r.declaration w s ⟨span, d⟩ p v ∨ ∃ cs, r.declarationStep w s ⟨span, d⟩ p v cs) →
      DeclarationRule r.target w s ⟨span, d⟩ p v

/-- The source rule holds with the *final* designated interpretation
restricted to the symbols present immediately after installation. -/
def Reached (t : Surface.Target) (finish : World) (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  ∃ (w v : World) (f : Extension v finish), DeclarationRule t w.frame s d p v.frame ∧
    @Core.Model.reduct v.types _ _ f.hom (finish.runtimeAt f.types_eq) = v.runtime ∧
    ∀ k c, v.lookup k = some c → finish.lookup k = some (c.map f.hom)

def Declared (t : Surface.Target) (finish : World) (k : Key) (d : Surface.DeclNode) : Prop :=
  ∃ s span p, s.path = k ∧ p.valid s ∧ Reached t finish s ⟨span, d⟩ p

end Silmaril.Logic.Lem.Classes.Adapter

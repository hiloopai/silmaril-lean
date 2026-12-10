module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Thms
public import Silmaril.Logic.Lem.Recursion.Source
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances

import Silmaril.Proofs.Logic.Lem.Standard.Declarations

/-! # Recover dedicated source rules and transfer named results to the prover institutions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard

variable {t : Surface.Target} {ss : Elaboration.Sources}

/-- These four inversion laws cover both direct and premise-based jobs.
Use them with the individual adapters' whole-file soundness theorems. -/
theorem Prepared.ownsRelations (p : Prepared t) : Indreln.Source.Adapter.OwnsRelations p.rules :=
  Proofs.relations p

theorem Prepared.governsRecursion (p : Prepared t) (ts bs) :
    Recursion.Source.Governed p.rules (.value (.recursive ts bs)) :=
  Proofs.recursion p ts bs

theorem Prepared.governsClass (p : Prepared t) (flag x arg ms) :
    Classes.Adapter.Governed p.rules (.classDef flag x arg ms) :=
  Proofs.classDef p flag x arg ms

theorem Prepared.governsInstance (p : Prepared t) (flag q c arg ds) :
    Classes.Adapter.Governed p.rules (.instanceDef flag q c arg ds) :=
  Proofs.instanceDef p flag q c arg ds

/-- An active relation group retains its least predicates and all requested
generated meanings in the final runtime, even after unrelated installations. -/
theorem Linked.relations (d : Linked t ss) {path ts rs rules}
    (src : Elaboration.InSources d.source.inputs path (.relations ts rs rules))
    (on : Elaboration.selected t ts) :
    Indreln.Source.Adapter.Realized d.development.world path rs rules :=
  Indreln.Source.Adapter.source_relations d.prepared.ownsRelations d.development src on

def Linked.signature (d : Linked t ss) := Development.adapted d.development

/-- Both rooms use the same source declaration and admit exactly the
reducts of the pinned linked contract. A false observation refutes validity. -/
theorem Linked.named_targets (d : Linked t ss) {key : Elaboration.Key} {b : Bool}
    (h : (d.development.claims.map fun c => (c.key, c.run)).lookup key = some b) :
    ∃ p, Development.named d.development key = some p ∧
      ((Development.plain.room d.signature).Entails ∅ p ↔ b = true) ∧
      (∀ V, ((Development.hol4 V).I.obj d.signature).Entails ∅
        (HOL4.FromLem.Family.sentence V p) ↔ b = true) ∧
      ((Development.isabelle.I.obj d.signature).Entails ∅ (ToIsabelle.translate p) ↔ b = true) := by
  obtain ⟨p, found, valid⟩ := Development.named_result d.development h
  exact ⟨p, found, valid, fun V => Set.image_empty _ ▸ (Development.hol4_entails d.signature ∅ p V).symm.trans valid,
    Set.image_empty _ ▸ (Development.isabelle_entails d.signature ∅ p).symm.trans valid⟩

end Silmaril.Logic.Lem.Standard

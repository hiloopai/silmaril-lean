module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances

/-! # Named conclusions in both induced prover institutions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard

variable {t : Surface.Target} {ss : Elaboration.Sources}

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

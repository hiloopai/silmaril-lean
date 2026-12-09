module

public import Silmaril.Cerberus.Bmc.ScalarRfScript.Defs
import Silmaril.Proofs.Cerberus.Bmc.ScalarRfScript.Codec
import Silmaril.Proofs.Cerberus.Bmc.ScalarRfScript.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ScalarRfScript

open CoreVariadic Preexec PreexecCat ScalarRfSmt
open Silmaril.Logic.Smt

/-- Every canonical declaration resolves to its declared sort. -/
theorem lookup_decl {n : Nat} {d : String × Ty} (h : d ∈ declarations n) :
    (declarations n).lookup d.1 = some d.2 :=
  Proofs.Cerberus.Bmc.ScalarRfScript.lookup_decl h

theorem declarations_nodup (n : Nat) : ((declarations n).map Prod.fst).Nodup :=
  Proofs.Cerberus.Bmc.ScalarRfScript.declarations_nodup n

theorem decode_agrees {n : Nat} {ρ : Model} (h : Sorted n ρ) (active : Fin n → Bool) :
    (inputs active).Agrees (declarations n) ρ active (decodeValues n ρ) :=
  Proofs.Cerberus.Bmc.ScalarRfScript.decode_agrees h active

theorem encode_sorted {n : Nat} (w : WitnessSmt.Choices n) (values : ScalarValues n) : Sorted n (encode w values) :=
  Proofs.Cerberus.Bmc.ScalarRfScript.encode_sorted w values

theorem encode_represents {n : Nat} (w : WitnessSmt.Choices n) (values : ScalarValues n) :
    WitnessSmt.Represents (encode w values) w :=
  Proofs.Cerberus.Bmc.ScalarRfScript.encode_represents w values

theorem decode_encode {n : Nat} (w : WitnessSmt.Choices n) (values : ScalarValues n) :
    decodeValues n (encode w values) = values :=
  Proofs.Cerberus.Bmc.ScalarRfScript.decode_encode w values

/-- Packaging assertions in the canonical context does not introduce duplicate
names or move declarations past the check command. -/
theorem context_wellFormed (n : Nat) (ts : List Term) :
    (CatSmt.script (declarations n) ts).wellFormed = true :=
  Proofs.Cerberus.Bmc.ScalarRfScript.context_wellFormed n ts

/-- The default model of the canonical context respects all declared sorts,
independently of the assertion list. -/
theorem context_default_sorted (n : Nat) (ts : List Term) :
    Sorted n (CatSmt.script (declarations n) ts).defaultModel :=
  Proofs.Cerberus.Bmc.ScalarRfScript.context_default_sorted n ts

theorem script_wellFormed {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length) :
    (script table sites x).wellFormed = true :=
  Proofs.Cerberus.Bmc.ScalarRfScript.script_wellFormed table sites x

theorem script_wellSorted {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length) :
    (script table sites x).wellSorted = true :=
  Proofs.Cerberus.Bmc.ScalarRfScript.script_wellSorted table sites x

/-- The single declaration context preserves the old witness block's exact
lookup semantics, and checks the sorts of both old and new declarations. -/
theorem holds_iff_joint {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length)
    (ρ : Model) : (script table sites x).Holds ρ ↔
      JointHolds table sites x (inputs x.active) (declarations (ids m.preexec).length) ρ :=
  Proofs.Cerberus.Bmc.ScalarRfScript.holds_iff_joint table sites x ρ

/-- Decode selectors, clocks and both value slots per vertex from one model. -/
theorem holds_iff {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (v : σ) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length)
    (ha : x.active = fun i => activeB m.preexec v (actionId m.preexec i)) (ρ : Model) :
    (script table sites x).Holds ρ ↔ Sorted (ids m.preexec).length ρ ∧
      ∃ hr : @WitnessSmt.InRange (ids m.preexec).length ρ,
        WitnessSmt.Passes (decodedFixed sites x (decodeValues _ ρ)) (WitnessSmt.decode ρ hr) ∧
          (decodeValues _ ρ).Copies x.active table.pairs :=
  Proofs.Cerberus.Bmc.ScalarRfScript.holds_iff table v sites x ha ρ

/-- Exact bounded satisfiability, with no additional value/selector models
or changes to the gate, clock, order or pinned CAT checks. -/
theorem sat_iff {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (v : σ) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length)
    (ha : x.active = fun i => activeB m.preexec v (actionId m.preexec i)) : (script table sites x).Sat ↔
      ∃ (w : WitnessSmt.Choices (ids m.preexec).length) (values : ScalarValues (ids m.preexec).length),
        WitnessSmt.Passes (decodedFixed sites x values) w ∧ values.Copies x.active table.pairs :=
  Proofs.Cerberus.Bmc.ScalarRfScript.sat_iff table v sites x ha

end Silmaril.Cerberus.Bmc.ScalarRfScript

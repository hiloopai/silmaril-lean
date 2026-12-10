module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Effects.Defs
import Silmaril.Proofs.Calculi.ForspControlCategory.Normalized.Effects

/-! # Primitive paths, ordered logs and typed arrows in embeddable models -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Institution
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open Silmaril.Elgot Silmaril.Semantics.NondeterministicTrace
attribute [local instance] typeModel

universe u v
variable {κ σ V K : Type (u + 1)} [AtomValues κ] [DecidableEq V] [DecidableEq K]
  {I : Entry.Interface κ V K} {m : Type (u + 1) → Type (u + 1)}
  [Monad m] [Iterate m] [LawfulMonad m] [LawfulElgotMonad m]

section Embedded

variable {P : FlatInstitution.Signature.{u, v} κ}
  (zero : Failure m) (e : Embedding m (May σ)) (M : Institution.Model m P)
  (E : Encoding (Atoms κ) σ P.Instr) {ambient : LambdaSSA.Semantics.Env E.Atom}
  {rel : ForspControl.Spec E.Atom E.Op E.State} (H : Exact rel ambient (E.instr (embed e M).raw))
include zero H

/-- Read individual results of the typed arrow through the supplied
iteration-preserving embedding. -/
theorem embedded_runs (a : Entry.RTL P I) (ρ : Input I) (xs : ForspControl.Code E.Atom E.Op)
    (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    (∃ fuel, Forsp.Runs ForspControl.rules rel fuel
      ((translateRTL E.opcode a).start (E.start I.slots (fields I ρ) xs s)) (.done (E.finish xs k x t))) ↔
      returns (e.map (denoteAt M.instructions (normalize a).val.typed.erase ρ)) s (k, x) t := by
  rw [rtl_runs E H, Proofs.embed_op zero]

/-- Faithfulness reflects equality back into the original monad. -/
theorem sat_embedded (a b : Entry.RTL P I) :
    (model I E rel).Sat (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      arrow M.instructions (normalize a).val.typed.erase = arrow M.instructions (normalize b).val.typed.erase :=
  Proofs.sat_embedded zero e M E H a b

end Embedded

variable {P : FlatInstitution.Signature.{u, u + 1} κ}
  (E : Encoding (Atoms κ) σ P.Instr) {ambient : LambdaSSA.Semantics.Env E.Atom}
  {rel : ForspControl.Spec E.Atom E.Op E.State}

/-- The mutable path can be refined to primitive-level deductions. -/
theorem primitive_runs (M : Institution.Model (May σ) P) (H : Exact rel ambient (E.instr M.raw))
    (a : Entry.RTL P I) (ρ : Input I) (xs : ForspControl.Code E.Atom E.Op)
    (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    (∃ fuel, Forsp.Runs ForspControl.rules rel fuel
      ((translateRTL E.opcode a).start (E.start I.slots (fields I ρ) xs s)) (.done (E.finish xs k x t))) ↔
      (((k, x), t), .unit) ∈ TraceAdequacy.sourcePaths (TraceView.sets.state σ)
        (mayFailure σ) a M ρ (s, .unit) := by
  rw [rtl_runs E H, TraceAdequacy.source_read, rtlDen_eq, ← rtlOp_eq]
  rfl

/-- An equation holds on legal Forsp packets exactly when the mutable
primitive paths have the same finite outcomes at every input and state. -/
theorem sat_paths (M : Institution.Model (May σ) P) (H : Exact rel ambient (E.instr M.raw))
    (a b : Entry.RTL P I) :
    (model I E rel).Sat (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ∀ ρ, TraceAdequacy.sourcePaths (TraceView.sets.state σ) (mayFailure σ) a M ρ =
        TraceAdequacy.sourcePaths (TraceView.sets.state σ) (mayFailure σ) b M ρ :=
  (sat_arrow E H a b).trans
    (TraceAdequacy.arrow_eq_iff_paths (TraceView.sets.state σ) (mayFailure σ) a b M)

/-- The trace view and stateful embedding may represent effects differently.
Both reflect equality of the same normalized positional arrows. -/
theorem sat_embedded_paths {W : Type (u + 1)} [Monoid W] (T : TraceView m W)
    (zero : Failure m) (e : Embedding m (May σ)) (M : Institution.Model m P)
    (H : Exact rel ambient (E.instr (embed e M).raw)) (a b : Entry.RTL P I) :
    (model I E rel).Sat (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ∀ ρ, TraceAdequacy.sourcePaths T zero a M ρ = TraceAdequacy.sourcePaths T zero b M ρ :=
  (sat_embedded zero e M E H a b).trans (TraceAdequacy.arrow_eq_iff_paths T zero a b M)

/-- The order of effects is retained even for a noncommutative log.
The target starts at the empty log and returns the complete word as state. -/
theorem log_runs [Monoid σ] (M : Institution.Model (Finite σ) P)
    (H : Exact rel ambient (E.instr (embed Silmaril.Elgot.WriterT.stateEmbedding M).raw))
    (a : Entry.RTL P I) (ρ : Input I) (xs : ForspControl.Code E.Atom E.Op)
    (k : Nat) (x : Value (Atoms κ)) (w : σ) :
    (∃ fuel, Forsp.Runs ForspControl.rules rel fuel
      ((translateRTL E.opcode a).start (E.start I.slots (fields I ρ) xs 1)) (.done (E.finish xs k x w))) ↔
      ((k, x), w) ∈ (TraceAdequacy.sourceOp σ a M ρ).outcomes := by
  rw [embedded_runs (TraceAdequacy.logFailure σ) _ M E H, TraceAdequacy.writer_returns,
    TraceAdequacy.sourceOp_eq, normalize_denote]
  simp only [one_mul, exists_eq_right, positionalDen]

end Silmaril.Calculi.ForspControlCategory.Normalized

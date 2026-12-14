module

public import Silmaril.Calculi.Forth.Control.Normalized.Institution.Thms
public import Silmaril.Calculi.Forth.Control.Category.Observations.Thms
public import Silmaril.Calculi.ForspControlCategory.Normalized.Effects.Thms

/-! # Finite tree returns, embedded Elgot interpretations and primitive paths -/

public section
namespace Silmaril.Calculi.Forth.Control.Normalized

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Institution
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open ForspControlCategory.Normalized (Encoding fields embed)
open Silmaril.Elgot Silmaril.Semantics.NondeterministicTrace
attribute [local instance] typeModel

universe u v
variable {κ σ V K : Type (u + 1)} [AtomValues κ] [DecidableEq V] [DecidableEq K]
  {I : Entry.Interface κ V K} {m : Type (u + 1) → Type (u + 1)}
  [Monad m] [Iterate m] [LawfulMonad m] [LawfulElgotMonad m]

section Arrows

variable {P : FlatInstitution.Signature.{u, v} κ}
  (E : Encoding (Atoms κ) σ P.Instr) {ambient : LambdaSSA.Semantics.Env E.Atom}
  {rel : Spec E.Atom E.Op E.State}

/-- Every successful finite return of the open Forth interaction tree. -/
theorem rtl_tree {M : Normalization.Institution.Model (May σ) P} (H : Exact rel ambient (E.instr M.raw))
    (a : Entry.RTL P I) (ρ : Input I) (xs : List (Cell E.Atom)) (s : σ) (out : Store E.Atom E.State) :
    Denotation.Returns rel (Denotation.tree rules
      (.start (translateRTL E.opcode a) (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s))) (.ok out) ↔
      ∃ k x t, returns (rtlOp σ a M ρ) s (k, x) t ∧ out = ⟨.jump k (E.value x) :: xs, E.world t⟩ :=
  Denotation.returns_iff.trans (compiled_iff E H (accepted E.opcode a)
    (fun i => (Entry.store_at I.names I.distinct I.context (toRecord I.context ρ) i).symm))

variable (zero : Failure m) (e : Embedding m (May σ)) (M : Normalization.Institution.Model m P)
  (H : Exact rel ambient (E.instr (embed e M).raw))
include zero H

theorem embedded_runs (a : Entry.RTL P I) (ρ : Input I) (xs : List (Cell E.Atom))
    (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    Effects.Exec rules rel
      (.start (translateRTL E.opcode a) (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s))
      (.ok ⟨.jump k (E.value x) :: xs, E.world t⟩) ↔
      returns (e.map (denoteAt M.instructions (normalize a).val.typed.erase ρ)) s (k, x) t := by
  rw [rtl_runs E H, normalize_op]
  exact (TraceAdequacy.denote_embedded_iff zero e M.compatible (normalize a).val.typed.erase
    (record_encodes I.context ρ) s t k x).symm

/-- Faithfulness reflects equations into the original monad. -/
theorem sat_embedded (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      arrow M.instructions (normalize a).val.typed.erase = arrow M.instructions (normalize b).val.typed.erase := by
  change (model E rel).behavior (observation I E) _ = (model E rel).behavior (observation I E) _ ↔ _
  rw [behavior_forsp E H, behavior_forsp E H]
  exact ForspControlCategory.Normalized.sat_embedded zero e M E ForspControlCategory.spec_exact a b

end Arrows

variable {P : FlatInstitution.Signature.{u, u + 1} κ}
  (E : Encoding (Atoms κ) σ P.Instr) {ambient : LambdaSSA.Semantics.Env E.Atom}
  {rel : Spec E.Atom E.Op E.State}

/-- Deductive paths resolve the individual primitive effects of the mutable graph. -/
theorem primitive_runs (M : Normalization.Institution.Model (May σ) P) (H : Exact rel ambient (E.instr M.raw))
    (a : Entry.RTL P I) (ρ : Input I) (xs : List (Cell E.Atom))
    (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    Effects.Exec rules rel
      (.start (translateRTL E.opcode a) (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s))
      (.ok ⟨.jump k (E.value x) :: xs, E.world t⟩) ↔
      (((k, x), t), .unit) ∈ TraceAdequacy.sourcePaths (TraceView.sets.state σ)
        (mayFailure σ) a M ρ (s, .unit) := by
  rw [rtl_runs E H, TraceAdequacy.source_read, rtlDen_eq, ← rtlOp_eq]
  rfl

theorem sat_paths (M : Normalization.Institution.Model (May σ) P) (H : Exact rel ambient (E.instr M.raw))
    (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ∀ ρ, TraceAdequacy.sourcePaths (TraceView.sets.state σ) (mayFailure σ) a M ρ =
        TraceAdequacy.sourcePaths (TraceView.sets.state σ) (mayFailure σ) b M ρ :=
  (sat_arrow E H a b).trans (TraceAdequacy.arrow_eq_iff_paths (TraceView.sets.state σ) (mayFailure σ) a b M)

theorem sat_embedded_paths {W : Type (u + 1)} [Monoid W] (T : TraceView m W)
    (zero : Failure m) (e : Embedding m (May σ)) (M : Normalization.Institution.Model m P)
    (H : Exact rel ambient (E.instr (embed e M).raw)) (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ∀ ρ, TraceAdequacy.sourcePaths T zero a M ρ = TraceAdequacy.sourcePaths T zero b M ρ :=
  (sat_embedded E zero e M H a b).trans (TraceAdequacy.arrow_eq_iff_paths T zero a b M)

/-- Writer effects accumulate in order, starting at the empty word. -/
theorem log_runs [Monoid σ] (M : Normalization.Institution.Model (Finite σ) P)
    (H : Exact rel ambient (E.instr (embed Silmaril.Elgot.WriterT.stateEmbedding M).raw))
    (a : Entry.RTL P I) (ρ : Input I) (xs : List (Cell E.Atom)) (k : Nat) (x : Value (Atoms κ)) (w : σ) :
    Effects.Exec rules rel
      (.start (translateRTL E.opcode a) (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world 1))
      (.ok ⟨.jump k (E.value x) :: xs, E.world w⟩) ↔
      ((k, x), w) ∈ (TraceAdequacy.sourceOp σ a M ρ).outcomes := by
  rw [embedded_runs E (TraceAdequacy.logFailure σ) _ M H, TraceAdequacy.writer_returns,
    TraceAdequacy.sourceOp_eq, normalize_denote]
  simp only [one_mul, exists_eq_right, positionalDen]

end Silmaril.Calculi.Forth.Control.Normalized

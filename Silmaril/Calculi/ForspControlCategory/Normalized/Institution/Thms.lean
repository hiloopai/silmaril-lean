module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Institution.Defs
import Silmaril.Proofs.Calculi.ForspControlCategory.Normalized.Institution

/-! # Satisfaction on admitted representatives of the λRTL institution -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized

open CategoryTheory Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Institution
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
attribute [local instance] typeModel

universe u v
variable {κ σ V K : Type (u + 1)} {P Q : FlatInstitution.Signature.{u, v} κ}
  {I : Entry.Interface κ V K} {A Φ Ψ : Type} [DecidableEq V] [DecidableEq K]

/-- The optional compiler on raw syntax returns the certified translation. -/
theorem accepted (ops : P.Instr → Φ) (a : Entry.RTL P I) :
    compile? (A := A) ops a.source I.exits I.names I.context = some (translateRTL ops a) :=
  Proofs.accepted ops a

/-- Literal naturality, including signature maps that identify opcodes. -/
theorem translate_map (f : P ⟶ Q) (ops : P.Instr → Φ) (ops' : Q.Instr → Ψ) (h : Φ → Ψ)
    (commutes : h ∘ ops = ops' ∘ f.toSignatureMap.instr) (a : Entry.RTL P I) :
    ForspCategory.rename (alphabetMap A h) (translateRTL ops a) = translateRTL ops' (a.map f) :=
  Proofs.translate_map f ops ops' h commutes a

variable [AtomValues κ] (E : Encoding (Atoms κ) σ P.Instr)
  {M : Normalization.Institution.Model (May σ) P} {ambient : LambdaSSA.Semantics.Env E.Atom}
  {rel : ForspControl.Spec E.Atom E.Op E.State} (H : Exact rel ambient (E.instr M.raw))
include H

/-- Counted runs preserve the entire suffix and agree with the operational
meaning of the mutable source. -/
theorem rtl_runs (a : Entry.RTL P I) (ρ : Input I) (xs : ForspControl.Code E.Atom E.Op)
    (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    (∃ fuel, Forsp.Runs ForspControl.rules rel fuel
      ((translateRTL E.opcode a).start (E.start I.slots (fields I ρ) xs s)) (.done (E.finish xs k x t))) ↔
      returns (rtlOp σ a M ρ) s (k, x) t :=
  runs_iff E H (accepted E.opcode a)
    (fun i => (Entry.store_at I.names I.distinct I.context (toRecord I.context ρ) i).symm)

/-- The observation is made in the shared Forsp model, on its concrete machine. -/
theorem behavior (a : Entry.RTL P I) (ρ : Input I) (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    judgment I E ρ s k x t ∈ (model I E rel).behavior (translateRTL E.opcode a) ↔
      returns (rtlOp σ a M ρ) s (k, x) t :=
  Proofs.behavior E H a ρ s k x t

/-- Identify the very same observation on the native typed Kleisli arrow. -/
theorem behavior_arrow (a : Entry.RTL P I) (ρ : Input I) (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    judgment I E ρ s k x t ∈ (model I E rel).behavior (translateRTL E.opcode a) ↔
      returns (denoteAt M.instructions (normalize a).val.typed.erase ρ) s (k, x) t := by
  have h := behavior E H a ρ s k x t
  rw [normalize_op, positionalOp_eq] at h
  exact h

/-- Equality in the mutable finite-path institution iff equality of Forsp
behaviors on legal packets. -/
theorem sat_eq (a b : Entry.RTL P I) :
    (model I E rel).Sat (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ((rtlOperational I σ).room Eq P).Sat ⟨M⟩ (rtlOpClass σ a, rtlOpClass σ b) :=
  Proofs.sat_eq E H a b

/-- Inclusion in the same two institutions, with initial and final states visible. -/
theorem sat_le (a b : Entry.RTL P I) :
    (model I E rel).Sat (.le (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ((rtlOperational I σ).room refines P).Sat ⟨M⟩ (rtlOpClass σ a, rtlOpClass σ b) :=
  Proofs.sat_le E H a b

theorem sat_arrow (a b : Entry.RTL P I) :
    (model I E rel).Sat (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      arrow M.instructions (normalize a).val.typed.erase = arrow M.instructions (normalize b).val.typed.erase := by
  rw [transfer_satisfies_iff (mayFailure σ), ← rtlOp_eq, ← rtlOp_eq]
  exact sat_eq E H a b

/-- The source and target model reducts agree on the translated syntax.
The public opcode map need only commute with the concrete interpretation. -/
theorem behavior_reduct (f : Q ⟶ P) (ops : Q.Instr → Φ) (h : Φ → E.Op)
    (commutes : h ∘ ops = E.opcode ∘ f.toSignatureMap.instr)
    (a : Entry.RTL Q I) (ρ : Input I) (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    judgment I E ρ s k x t ∈ ((model I E rel).reduct (alphabetMap E.Atom h)).behavior (translateRTL ops a) ↔
      returns (rtlOp σ a (reduct f M) ρ) s (k, x) t :=
  Proofs.behavior_reduct E H f ops h commutes a ρ s k x t

omit H in
/-- Canonical Forsp models suffice to separate the existing operational
program classes. The chosen source representative does not matter. -/
theorem class_eq_iff (a b : Entry.RTL P I) :
    rtlOpClass σ a = rtlOpClass σ b ↔ ∀ M : Institution.Model (May σ) P,
      (model I E (ForspControl.spec (fun _ => .unit) (E.instr M.raw))).Sat
        (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) :=
  Proofs.class_eq_iff E a b

end Silmaril.Calculi.ForspControlCategory.Normalized

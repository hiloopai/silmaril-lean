module

public import Silmaril.Calculi.Forth.Control.Normalized.Institution.Defs
import Silmaril.Proofs.Calculi.Forth.Control.Normalized.Institution

/-! # Compile admitted graphs and compare their observations on legal packets -/

public section
namespace Silmaril.Calculi.Forth.Control.Normalized

open CategoryTheory Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Institution
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open ForspControlCategory.Normalized (Encoding fields judgment refines)
attribute [local instance] LambdaSSA.Semantics.Interaction.Typed.typeModel

universe u v
variable {κ σ V K : Type (u + 1)} {P Q : FlatInstitution.Signature.{u, v} κ}
  {I : Entry.Interface κ V K} {A Φ Ψ : Type} [DecidableEq V] [DecidableEq K]

/-- The partial compiler accepts every admitted representative. -/
theorem accepted (ops : P.Instr → Φ) (a : Entry.RTL P I) :
    compile? (A := A) ops a.source I.exits I.names I.context = some (translateRTL ops a) :=
  Proofs.accepted ops a

/-- Renaming public opcodes commutes with compilation. -/
theorem translate_map (f : P ⟶ Q) (ops : P.Instr → Φ) (ops' : Q.Instr → Ψ) (h : Φ → Ψ)
    (commutes : h ∘ ops = ops' ∘ f.toSignatureMap.instr) (a : Entry.RTL P I) :
    Alphabet.mapCode (alphabetMap A h) (translateRTL ops a) = translateRTL ops' (a.map f) :=
  Proofs.translate_map f ops ops' h commutes a

variable [AtomValues κ] (E : Encoding (Atoms κ) σ P.Instr)
  {M : Normalization.Institution.Model (May σ) P} {ambient : LambdaSSA.Semantics.Env E.Atom}
  {rel : Spec E.Atom E.Op E.State} (H : Exact rel ambient (E.instr M.raw))
include H

/-- Independent mutable evaluation, with the external exit and primitive state. -/
theorem rtl_runs (a : Entry.RTL P I) (ρ : Input I) (xs : List (Cell E.Atom))
    (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    Effects.Exec rules rel
      (.start (translateRTL E.opcode a) (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s))
      (.ok ⟨.jump k (E.value x) :: xs, E.world t⟩) ↔ returns (rtlOp σ a M ρ) s (k, x) t :=
  Proofs.rtl_runs E H a ρ xs s k x t

/-- The concrete Forth observation restricted to legal input packets. -/
theorem behavior (a : Entry.RTL P I) (ρ : Input I) (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    judgment I E ρ s k x t ∈ (model E rel).behavior (observation I E) (translateRTL E.opcode a) ↔
      returns (rtlOp σ a M ρ) s (k, x) t :=
  Proofs.behavior E H a ρ s k x t

/-- The two compilers observe the same relation on the same packet carrier. -/
theorem behavior_forsp (a : Entry.RTL P I) :
    (model E rel).behavior (observation I E) (translateRTL E.opcode a) =
      (ForspControlCategory.Normalized.model I E (ForspControl.spec ambient (E.instr M.raw))).behavior
        (ForspControlCategory.Normalized.translateRTL E.opcode a) :=
  Proofs.same E H a

/-- Equality of finite outcomes is preserved and reflected. -/
theorem sat_eq (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ((rtlOperational I σ).room Eq P).Sat ⟨M⟩ (rtlOpClass σ a, rtlOpClass σ b) :=
  Proofs.sat_eq E H a b

/-- Refinement compares finite outcomes, including the final primitive state. -/
theorem sat_le (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.le (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ((rtlOperational I σ).room refines P).Sat ⟨M⟩ (rtlOpClass σ a, rtlOpClass σ b) :=
  Proofs.sat_le E H a b

/-- Source and target reducts agree under a commuting change of opcodes. -/
theorem behavior_reduct (f : Q ⟶ P) (ops : Q.Instr → Φ) (h : Φ → E.Op)
    (commutes : h ∘ ops = E.opcode ∘ f.toSignatureMap.instr)
    (a : Entry.RTL Q I) (ρ : Input I) (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    judgment I E ρ s k x t ∈ ((model E rel).reduct (alphabetMap E.Atom h)).behavior
        (observation I E) (translateRTL ops a) ↔ returns (rtlOp σ a (reduct f M) ρ) s (k, x) t :=
  Proofs.behavior_reduct E H f ops h commutes a ρ s k x t

/-- Compare the actual typed positional arrows under the stateful powerset model. -/
theorem sat_arrow (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      arrow M.instructions (normalize a).val.typed.erase = arrow M.instructions (normalize b).val.typed.erase := by
  rw [transfer_satisfies_iff (mayFailure σ), ← rtlOp_eq, ← rtlOp_eq]
  exact sat_eq E H a b

/-- Feed a primitive-state outcome into an arbitrary Forth suffix. -/
theorem rtl_append (a : Entry.RTL P I) (ρ : Input I) (xs : List (Cell E.Atom)) (s : σ)
    (q : Program E.Atom E.Op) (out : Store E.Atom E.State) :
    Effects.Exec rules rel
      (.start (translateRTL E.opcode a ++ q) (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s)) (.ok out) ↔
      ∃ k x t, returns (rtlOp σ a M ρ) s (k, x) t ∧
        Effects.Exec rules rel (.start q (.jump k (E.value x) :: xs) (E.world t)) (.ok out) :=
  Proofs.rtl_append E H a ρ xs s q out

/-- Refinement on legal packets is exactly inclusion of successful stores
after any common continuation, uniformly in the caller stack. -/
theorem sat_le_context (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.le (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ∀ (ρ : Input I) (xs : List (Cell E.Atom)) (s : σ) (q : Program E.Atom E.Op) (out : Store E.Atom E.State),
        Effects.Exec rules rel (.start (translateRTL E.opcode a ++ q)
          (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s)) (.ok out) →
        Effects.Exec rules rel (.start (translateRTL E.opcode b ++ q)
          (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s)) (.ok out) :=
  Proofs.sat_le_context E H a b

/-- The equation characterizes interchangeability in every such continuation. -/
theorem sat_eq_context (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ∀ (ρ : Input I) (xs : List (Cell E.Atom)) (s : σ) (q : Program E.Atom E.Op) (out : Store E.Atom E.State),
        Effects.Exec rules rel (.start (translateRTL E.opcode a ++ q)
          (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s)) (.ok out) ↔
        Effects.Exec rules rel (.start (translateRTL E.opcode b ++ q)
          (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s)) (.ok out) :=
  Proofs.sat_eq_context E H a b

omit H in
/-- Canonical Forth models separate the operational classes of admitted representatives. -/
theorem class_eq_iff (a b : Entry.RTL P I) :
    rtlOpClass σ a = rtlOpClass σ b ↔ ∀ M : Normalization.Institution.Model (May σ) P,
      (model E (spec (fun _ => .unit) (E.instr M.raw))).Sat (observation I E)
        (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) :=
  Proofs.class_eq_iff E a b

end Silmaril.Calculi.Forth.Control.Normalized

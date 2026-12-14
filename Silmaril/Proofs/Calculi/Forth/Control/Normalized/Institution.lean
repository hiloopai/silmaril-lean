module

public import Silmaril.Calculi.Forth.Control.Normalized.Institution.Defs
public import Silmaril.Calculi.ForspControlCategory.Normalized.Institution.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Destructure.InstructionMap.Thms

/-! # Compile admitted graphs and compare their observations on legal packets -/

public section
namespace Silmaril.Calculi.Forth.Control.Normalized.Proofs

open CategoryTheory Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Institution
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open ForspControlCategory.Normalized (Encoding fields judgment refines)
open Silmaril.SSA.LambdaRTL (CFG)

universe u v
variable {κ σ V K : Type (u + 1)} {P Q : FlatInstitution.Signature.{u, v} κ}
  {I : Entry.Interface κ V K} {A Φ Ψ : Type} [DecidableEq V] [DecidableEq K]

theorem accepted (ops : P.Instr → Φ) (a : Entry.RTL P I) :
    compile? (A := A) ops a.source I.exits I.names I.context = some (translateRTL ops a) := by
  obtain ⟨g, ⟨s, ⟨count, internal, code, typed⟩, len, ok⟩, compiled⟩ := a
  change s = CFG.Cyclic.Versioning.compile g at compiled
  subst s
  change (CFG.Cyclic.Versioning.compile g).blocks.length = count at len
  subst count
  change elaborateAt _ _ _ _ rfl = some code at ok
  rw [elaborateAt_eq] at ok
  change Bridge.NamedFlat.compile g I.exits I.names = some code at ok
  change compile? ops g I.exits I.names I.context = some (emit ops I.context code.erase)
  rw [compile?, ok]
  rfl

theorem translate_map (f : P ⟶ Q) (ops : P.Instr → Φ) (ops' : Q.Instr → Ψ) (h : Φ → Ψ)
    (commutes : h ∘ ops = ops' ∘ f.toSignatureMap.instr) (a : Entry.RTL P I) :
    Alphabet.mapCode (alphabetMap A h) (translateRTL ops a) = translateRTL ops' (a.map f) := by
  unfold translateRTL emit
  rw [rename_entry, LambdaSSA.Region.mapInstr_comp, commutes, normalize_map]
  change _ = entry
    ((((normalize a).val.code.mapInstr f.toSignatureMap.instr).erase.packInputsDestructure
      I.context.toList).mapInstr ops')
  rw [LambdaSSA.FiniteCFG.erase_mapInstr, ← LambdaSSA.Region.packInputsDestructure_mapInstr,
    LambdaSSA.Region.mapInstr_comp]

variable [AtomValues κ] (E : Encoding (Atoms κ) σ P.Instr)
  {M : Normalization.Institution.Model (May σ) P} {ambient : LambdaSSA.Semantics.Env E.Atom}
  {rel : Spec E.Atom E.Op E.State} (H : Exact rel ambient (E.instr M.raw))
include H

theorem rtl_runs (a : Entry.RTL P I) (ρ : Input I) (xs : List (Cell E.Atom))
    (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    Effects.Exec rules rel
      (.start (translateRTL E.opcode a) (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s))
      (.ok ⟨.jump k (E.value x) :: xs, E.world t⟩) ↔ returns (rtlOp σ a M ρ) s (k, x) t :=
  Normalized.compiled_at E H (accepted E.opcode a)
    (fun i => (Entry.store_at I.names I.distinct I.context (toRecord I.context ρ) i).symm)

theorem behavior (a : Entry.RTL P I) (ρ : Input I) (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    judgment I E ρ s k x t ∈ (model E rel).behavior (observation I E) (translateRTL E.opcode a) ↔
      returns (rtlOp σ a M ρ) s (k, x) t := by
  rw [model, Forth.Institution.Model.behavior_concrete]
  exact rtl_runs E H a ρ [] s k x t

/-- The legal inputs and both output carriers are exhausted by these judgments. -/
theorem same (a : Entry.RTL P I) :
    (model E rel).behavior (observation I E) (translateRTL E.opcode a) =
      (ForspControlCategory.Normalized.model I E (ForspControl.spec ambient (E.instr M.raw))).behavior
        (ForspControlCategory.Normalized.translateRTL E.opcode a) := by
  apply Set.ext
  rintro ⟨⟨⟨_, ρ, rfl⟩, u⟩, k, y, v⟩
  obtain ⟨s, rfl⟩ := E.world.surjective u
  obtain ⟨x, rfl⟩ := E.value.surjective y
  obtain ⟨t, rfl⟩ := E.world.surjective v
  exact (behavior E H a ρ s k x t).trans
    (ForspControlCategory.Normalized.behavior E ForspControlCategory.spec_exact a ρ s k x t).symm

theorem sat_eq (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ((rtlOperational I σ).room Eq P).Sat ⟨M⟩ (rtlOpClass σ a, rtlOpClass σ b) := by
  change (model E rel).behavior (observation I E) _ = (model E rel).behavior (observation I E) _ ↔ _
  rw [same E H, same E H]
  exact ForspControlCategory.Normalized.sat_eq E ForspControlCategory.spec_exact a b

theorem sat_le (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.le (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ((rtlOperational I σ).room refines P).Sat ⟨M⟩ (rtlOpClass σ a, rtlOpClass σ b) := by
  change (model E rel).behavior (observation I E) _ ⊆ (model E rel).behavior (observation I E) _ ↔ _
  rw [same E H, same E H]
  exact ForspControlCategory.Normalized.sat_le E ForspControlCategory.spec_exact a b

theorem behavior_reduct (f : Q ⟶ P) (ops : Q.Instr → Φ) (h : Φ → E.Op)
    (commutes : h ∘ ops = E.opcode ∘ f.toSignatureMap.instr)
    (a : Entry.RTL Q I) (ρ : Input I) (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    judgment I E ρ s k x t ∈ ((model E rel).reduct (alphabetMap E.Atom h)).behavior
        (observation I E) (translateRTL ops a) ↔ returns (rtlOp σ a (reduct f M) ρ) s (k, x) t := by
  rw [Forth.Institution.Model.behavior_reduct, translate_map f ops E.opcode h commutes]
  refine (behavior E H (a.map f) ρ s k x t).trans ?_
  rw [rtlOp_eq, rtlOp_eq, rtl_map]
  rfl

theorem rtl_append (a : Entry.RTL P I) (ρ : Input I) (xs : List (Cell E.Atom)) (s : σ)
    (q : Program E.Atom E.Op) (out : Store E.Atom E.State) :
    Effects.Exec rules rel
      (.start (translateRTL E.opcode a ++ q) (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s)) (.ok out) ↔
      ∃ k x t, returns (rtlOp σ a M ρ) s (k, x) t ∧
        Effects.Exec rules rel (.start q (.jump k (E.value x) :: xs) (E.world t)) (.ok out) :=
  Normalized.append_iff E H (accepted E.opcode a)
    (fun i => (Entry.store_at I.names I.distinct I.context (toRecord I.context ρ) i).symm) q

theorem sat_le_context (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.le (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ∀ (ρ : Input I) (xs : List (Cell E.Atom)) (s : σ) (q : Program E.Atom E.Op) (out : Store E.Atom E.State),
        Effects.Exec rules rel (.start (translateRTL E.opcode a ++ q)
          (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s)) (.ok out) →
        Effects.Exec rules rel (.start (translateRTL E.opcode b ++ q)
          (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s)) (.ok out) := by
  rw [sat_le E H]
  change (∀ ρ, refines (rtlOp σ a M ρ) (rtlOp σ b M ρ)) ↔ _
  constructor
  · intro h ρ xs s q out run
    obtain ⟨k, x, t, src, next⟩ := (rtl_append E H a ρ xs s q out).mp run
    exact (rtl_append E H b ρ xs s q out).mpr ⟨k, x, t, h ρ s k x t src, next⟩
  · intro h ρ s k x t src
    have sub := h ρ [] s [] ⟨[.jump k (E.value x)], E.world t⟩
    simp only [List.append_nil] at sub
    exact (rtl_runs E H b ρ [] s k x t).mp (sub ((rtl_runs E H a ρ [] s k x t).mpr src))

theorem sat_eq_context (a b : Entry.RTL P I) :
    (model E rel).Sat (observation I E) (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ∀ (ρ : Input I) (xs : List (Cell E.Atom)) (s : σ) (q : Program E.Atom E.Op) (out : Store E.Atom E.State),
        Effects.Exec rules rel (.start (translateRTL E.opcode a ++ q)
          (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s)) (.ok out) ↔
        Effects.Exec rules rel (.start (translateRTL E.opcode b ++ q)
          (.val (E.packet I.slots (fields I ρ)) :: xs) (E.world s)) (.ok out) := by
  constructor
  · intro h ρ xs s q out
    exact ⟨(sat_le_context E H a b).mp (le_of_eq h) ρ xs s q out,
      (sat_le_context E H b a).mp (le_of_eq h.symm) ρ xs s q out⟩
  · intro h
    exact Set.Subset.antisymm
      ((sat_le_context E H a b).mpr (fun ρ xs s q out => (h ρ xs s q out).mp))
      ((sat_le_context E H b a).mpr (fun ρ xs s q out => (h ρ xs s q out).mpr))

omit H in
theorem class_eq_iff (a b : Entry.RTL P I) :
    rtlOpClass σ a = rtlOpClass σ b ↔ ∀ M : Normalization.Institution.Model (May σ) P,
      (model E (spec (fun _ => .unit) (E.instr M.raw))).Sat (observation I E)
        (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) := by
  rw [ForspControlCategory.Normalized.class_eq_iff E]
  exact forall_congr' fun M =>
    (ForspControlCategory.Normalized.sat_eq E (M := M) ForspControlCategory.spec_exact a b).trans
      (sat_eq E (M := M) spec_exact a b).symm

end Silmaril.Calculi.Forth.Control.Normalized.Proofs

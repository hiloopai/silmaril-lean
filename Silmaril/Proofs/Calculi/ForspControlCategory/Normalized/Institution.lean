module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Institution.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Destructure.InstructionMap.Thms

/-! # Admission, relabelling and comparison of the two institutions -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized.Proofs

open CategoryTheory Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Institution
open LambdaSSA.Semantics.Interaction.Typed (AtomValues)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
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
    ForspCategory.rename (alphabetMap A h) (translateRTL ops a) = translateRTL ops' (a.map f) := by
  unfold translateRTL emit
  rw [rename_entry, LambdaSSA.Region.mapInstr_comp, commutes, normalize_map]
  change _ = compileEntry
    ((((normalize a).val.code.mapInstr f.toSignatureMap.instr).erase.packInputsDestructure
      I.context.toList).mapInstr ops')
  rw [LambdaSSA.FiniteCFG.erase_mapInstr, ← LambdaSSA.Region.packInputsDestructure_mapInstr,
    LambdaSSA.Region.mapInstr_comp]

variable [AtomValues κ] (E : Encoding (Atoms κ) σ P.Instr)
  {M : Normalization.Institution.Model (May σ) P} {ambient : LambdaSSA.Semantics.Env E.Atom}
  {rel : ForspControl.Spec E.Atom E.Op E.State} (H : Exact rel ambient (E.instr M.raw))

omit [DecidableEq V] [DecidableEq K] in
private theorem covers (io : (Packet I E × E.State) × (Nat × Value E.Atom × E.State)) :
    ∃ ρ s k x t, judgment I E ρ s k x t = io := by
  obtain ⟨⟨⟨_, ρ, rfl⟩, u⟩, k, y, v⟩ := io
  obtain ⟨s, rfl⟩ := E.world.surjective u
  obtain ⟨x, rfl⟩ := E.value.surjective y
  obtain ⟨t, rfl⟩ := E.world.surjective v
  exact ⟨ρ, s, k, x, t, rfl⟩

include H

theorem behavior (a : Entry.RTL P I) (ρ : Input I) (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    judgment I E ρ s k x t ∈ (model I E rel).behavior (translateRTL E.opcode a) ↔
      returns (rtlOp σ a M ρ) s (k, x) t := by
  change (∃ st out, st = E.start I.slots (fields I ρ) [] s ∧
    ForspCategory.denote ForspControl.rules rel
      (ForspCategory.rename (𝟙 (signature E.Atom E.Op)) (translateRTL E.opcode a)) st out ∧
      out = .ok (E.finish [] k x t)) ↔ _
  rw [ForspCategory.rename_id]
  simp only [exists_and_left, exists_eq_left, exists_eq_right]
  exact Normalized.boxed_iff E H (accepted E.opcode a)
    (fun i => (Entry.store_at I.names I.distinct I.context (toRecord I.context ρ) i).symm)

theorem sat_le (a b : Entry.RTL P I) :
    (model I E rel).Sat (.le (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ∀ ρ, refines (rtlOp σ a M ρ) (rtlOp σ b M ρ) := by
  constructor
  · intro h ρ s k x t run
    exact (behavior E H b ..).mp (h ((behavior E H a ..).mpr run))
  · intro h io run
    obtain ⟨ρ, s, k, x, t, rfl⟩ := covers E io
    exact (behavior E H b ..).mpr (h ρ s k x t ((behavior E H a ..).mp run))

theorem sat_eq (a b : Entry.RTL P I) :
    (model I E rel).Sat (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      ∀ ρ, rtlOp σ a M ρ = rtlOp σ b M ρ := by
  constructor
  · intro h ρ
    funext s
    apply Set.ext
    rintro ⟨⟨k, x⟩, t⟩
    refine (behavior E H a ρ s k x t).symm.trans (?_ : _ ↔ returns (rtlOp σ b M ρ) s (k, x) t)
    exact (Set.ext_iff.mp h _).trans (behavior E H b ρ s k x t)
  · intro h
    apply Set.ext
    intro io
    obtain ⟨ρ, s, k, x, t, rfl⟩ := covers E io
    refine (behavior E H a ρ s k x t).trans ?_
    rw [h]
    exact (behavior E H b ρ s k x t).symm

theorem behavior_reduct (f : Q ⟶ P) (ops : Q.Instr → Φ) (h : Φ → E.Op)
    (commutes : h ∘ ops = E.opcode ∘ f.toSignatureMap.instr)
    (a : Entry.RTL Q I) (ρ : Input I) (s : σ) (k : Nat) (x : Value (Atoms κ)) (t : σ) :
    judgment I E ρ s k x t ∈ ((model I E rel).reduct (alphabetMap E.Atom h)).behavior (translateRTL ops a) ↔
      returns (rtlOp σ a (reduct f M) ρ) s (k, x) t := by
  rw [ForspCategory.Model.behavior_reduct, translate_map f ops E.opcode h commutes]
  refine (behavior E H (a.map f) ρ s k x t).trans ?_
  rw [rtlOp_eq, rtlOp_eq, rtl_map]
  rfl

omit H in
theorem class_eq_iff (a b : Entry.RTL P I) :
    rtlOpClass σ a = rtlOpClass σ b ↔ ∀ M : Institution.Model (May σ) P,
      (model I E (ForspControl.spec (fun _ => .unit) (E.instr M.raw))).Sat
        (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) := by
  constructor
  · intro h M
    refine (sat_eq E (M := M) spec_exact a b).mpr ?_
    exact fun ρ => congrArg (fun z => z.val M ρ) h
  · intro h
    apply Subtype.ext
    funext M ρ
    exact (sat_eq E (M := M) spec_exact a b).mp (h M) ρ

end Silmaril.Calculi.ForspControlCategory.Normalized.Proofs

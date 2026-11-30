module

public import Silmaril.ProofFormats.ProblemRepresentation.Defs
public import Silmaril.Formats.PER.Thms
import Silmaril.Proofs.ProofFormats.ProblemRepresentation.Basic

public section

namespace Silmaril.ProofFormats.ProblemRepresentation

open Silmaril.Formats (PER)

universe u v

variable {Raw Intermediate Core : Type} {M : Type u} {N : Type v}

theorem checkEquivalent_iff [DecidableEq Core] (decode : Raw → Option Core) (a b : Raw) :
    checkEquivalent decode a b = true ↔ (PER.ofDecoder decode).rel a b :=
  Proofs.ProofFormats.ProblemRepresentation.checkEquivalent_iff decode a b

theorem decodePull_comp (R : PER Core) (outer : Raw → Option Intermediate)
    (inner : Intermediate → Option Core) (a b : Raw) :
    (R.decodePull (fun x => (outer x).bind inner)).rel a b ↔
      ((R.decodePull inner).decodePull outer).rel a b :=
  Proofs.ProofFormats.ProblemRepresentation.decodePull_comp R outer inner a b

theorem modelPER_decode_dom (holds : Core → M → Prop) (decode : Raw → Option Core) (a : Raw) :
    ((modelPER holds).decodePull decode).Dom a ↔ ∃ x, decode a = some x :=
  Proofs.ProofFormats.ProblemRepresentation.modelPER_decode_dom holds decode a

/-- Exact recovery gives agreement under every model. -/
theorem decoder_sub_modelPER (holds : Core → M → Prop) (decode : Raw → Option Core) :
    (PER.ofDecoder decode).Sub ((modelPER holds).decodePull decode) :=
  fun {_ _} ⟨x, ha, hb⟩ => ⟨x, x, ha, hb, fun _ => Iff.rfl⟩

variable {p q r : M → Prop} {s : N → Prop}

theorem Refines.refl (p : M → Prop) : Refines p p := fun _ h => h

theorem Refines.trans (h : Refines p q) (k : Refines q r) : Refines p r :=
  fun m hm => k m (h m hm)

theorem decodedRefines_preorder (holds : Core → M → Prop) (decode : Raw → Option Core) :
    IsPreorderOn (PER.ofDecoder decode).Dom (DecodedRefines holds decode) := by
  have h := EncRel.Lift.isPreorderOn (R := fun a b => Refines (holds a) (holds b))
    (EncRel.ofDecoder_functional decode) (fun _ => Refines.refl _) (fun {_ _ _} => Refines.trans)
  exact ⟨fun a ha => h.refl a ((PER.ofDecoder_dom decode a).mp ha), fun {_ _ _} ha hb => h.trans ha hb⟩

theorem modelPER_iff_refines (holds : Core → M → Prop) (a b : Core) :
    (modelPER holds).rel a b ↔ Refines (holds a) (holds b) ∧ Refines (holds b) (holds a) :=
  ⟨fun h => ⟨fun m => (h m).mp, fun m => (h m).mpr⟩, fun ⟨h, k⟩ m => ⟨h m, k m⟩⟩

theorem ModelMap.sat (f : ModelMap p s) : (∃ m, p m) → ∃ n, s n :=
  fun ⟨m, hm⟩ => ⟨f.map m, f.preserves m hm⟩

theorem ModelMap.unsat (f : ModelMap p s) : (¬ ∃ n, s n) → ¬ ∃ m, p m :=
  fun h hm => h (f.sat hm)

end Silmaril.ProofFormats.ProblemRepresentation

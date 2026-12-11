module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Effects.Defs

/-! # Comparison of embedded typed arrows with concrete boxed judgments -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized.Proofs

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat
open Normalization Normalization.Institution
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open Silmaril.Elgot (Embedding Iterate LawfulElgotMonad)
attribute [local instance] typeModel

universe u v
variable {κ σ V K : Type (u + 1)} [AtomValues κ] [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{u, v} κ} {I : Entry.Interface κ V K}
  {m : Type (u + 1) → Type (u + 1)} [Monad m] [Iterate m] [LawfulMonad m] [LawfulElgotMonad m]
  (zero : Failure m) (e : Embedding m (May σ)) (M : Institution.Model m P)
include zero

theorem embed_op (a : Entry.RTL P I) (ρ : Input I) :
    rtlOp σ a (embed e M) ρ = e.map (denoteAt M.instructions (normalize a).val.typed.erase ρ) := by
  rw [normalize_op]
  funext s
  apply Set.ext
  rintro ⟨⟨k, x⟩, t⟩
  exact (TraceAdequacy.denote_embedded_iff zero e M.compatible (normalize a).val.typed.erase
    (record_encodes I.context ρ) s t k x).symm

theorem sat_embedded (E : Encoding (Atoms κ) σ P.Instr)
    {ambient : LambdaSSA.Semantics.Env E.Atom} {rel : ForspControl.Spec E.Atom E.Op E.State}
    (H : Exact rel ambient (E.instr (embed e M).raw)) (a b : Entry.RTL P I) :
    (model I E rel).Sat (.eq (translateRTL E.opcode a) (translateRTL E.opcode b)) ↔
      arrow M.instructions (normalize a).val.typed.erase = arrow M.instructions (normalize b).val.typed.erase := by
  rw [Normalized.sat_eq E H, arrow_eq_iff]
  change (∀ ρ, rtlOp σ a (embed e M) ρ = rtlOp σ b (embed e M) ρ) ↔ _
  simp only [embed_op zero, e.injective.eq_iff]

end Silmaril.Calculi.ForspControlCategory.Normalized.Proofs

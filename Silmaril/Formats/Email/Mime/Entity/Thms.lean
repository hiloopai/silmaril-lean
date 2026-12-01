module

public import Silmaril.Formats.Email.Mime.Entity.Defs
import Silmaril.Proofs.Formats.Email.Mime.Entity.Embedding
import Silmaril.Proofs.Formats.Email.Mime.Entity.Multipart

/-! # Exact embeddings into the MIME content relation -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Entity

open Transfer
open Silmaril.Proofs.Formats.Email.Mime.Entity

variable {M : Type} {r : Reader M} {ctx : Context} {h : Headers} {w p : Octets} {use : LeafUse}

/-- The executable splitter accepts exactly the RFC line partitions,
including the original preamble, ordered part octets and epilogue. -/
theorem splitMultipart?_iff {boundary : String} {wire : Octets} {split : Split} :
    splitMultipart? boundary wire = some split ↔ MultipartSyntax boundary wire split := split_exact

/-- The leaf embedding both preserves and reflects the transfer relation. -/
theorem leaf_iff {k : Encoding} (hp : plan? r.policy r.caps ctx h = some (.leaf k use)) :
    Body r ctx h w (.leaf use p) ↔ Decodes r.transfer k w p := leaf_transfer hp

theorem opaque_iff : Body r ctx h w (.opaque p) ↔
    plan? r.policy r.caps ctx h = some .opaque ∧ w = p := by
  constructor
  · intro d; cases d with | «opaque» hp => exact ⟨hp, rfl⟩
  · rintro ⟨hp, rfl⟩; exact .opaque hp

theorem rejects_of_plan_none {v : Content M} (hp : plan? r.policy r.caps ctx h = none) :
    ¬ Body r ctx h w v := by
  intro d
  cases d <;> simp_all

/-- Compose an arbitrary payload format with the leaf embedding. -/
theorem leaf_comp_iff {A : Type} {inner : EncRel Octets A} {v : A} {k : Encoding}
    (hp : plan? r.policy r.caps ctx h = some (.leaf k use)) :
    (∃ p, Body r ctx h w (.leaf use p) ∧ inner p v) ↔ ((Decodes r.transfer k).comp inner) w v :=
  exists_congr fun _ => and_congr_left fun _ => leaf_iff hp

theorem leaf_of_decode {A : Type} {inner : EncRel Octets A} {v : A} {k : Encoding}
    (hp : plan? r.policy r.caps ctx h = some (.leaf k use))
    (hd : decode? r.transfer k w = some p) (hi : inner p v) :
    ∃ q, Body r ctx h w (.leaf use q) ∧ inner q v := (leaf_comp_iff hp).mpr (decode_comp hd hi)

theorem multipart_iff {kind : MultipartKind} {vs : List (Headers × Content M)} :
    Body r ctx h w (.multipart kind vs) ↔
    ∃ k b p split, plan? r.policy r.caps ctx h = some (.multipart k kind b) ∧
      Decodes r.transfer k w p ∧ MultipartSyntax b p split ∧ Parts r kind.context split.parts vs :=
  multipart_inv

/-- Reflection exposes the shared parser's semantic witness on exactly the
decoded body, as well as the recursively interpreted child. -/
theorem encapsulated_iff {m : M} {inner : Headers} {v : Content M} :
    Body r ctx h w (.encapsulated m inner v) ↔
    ∃ k p f, plan? r.policy r.caps ctx h = some (.encapsulated k) ∧ Decodes r.transfer k w p ∧
      MessageFrame (r.embedded false).imf .embedded p f m inner ∧ Body (r.embedded false) .ordinary inner f.payload v := encapsulated_inv

theorem flat_parts_iff (ws : List Octets) (as : List LeafPart) :
    Parts r ctx ws (as.map LeafPart.embed) ↔ List.Forall₂ (LeafPart.Matches r ctx) ws as :=
  flat_parts ws as

/-- The flat multipart subset has exactly the same octets and ordered leaves
inside the recursive relation. Each leaf is framed and decoded independently. -/
theorem flat_multipart_iff {kind : MultipartKind} (as : List LeafPart) :
    Body r ctx h w (.multipart kind (as.map LeafPart.embed)) ↔
    ∃ k b p split, plan? r.policy r.caps ctx h = some (.multipart k kind b) ∧
      Decodes r.transfer k w p ∧ MultipartSyntax b p split ∧
      List.Forall₂ (LeafPart.Matches r kind.context) split.parts as := by
  simp only [multipart_iff, flat_parts_iff]

end Silmaril.Formats.Email.Mime.Entity

module

public import Silmaril.Formats.Email.Mime.Entity.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Email.Mime.Entity

open Silmaril.Formats.Email.Mime.Entity
open Silmaril.Formats.Email.Mime.Transfer

variable {M : Type} {r : Reader M} {ctx : Context} {h : Headers} {w p : Octets} {use : LeafUse}

theorem leaf_inv : Body r ctx h w (.leaf use p) ↔
    ∃ k, plan? r.policy r.caps ctx h = some (.leaf k use) ∧ Decodes r.transfer k w p := by
  constructor
  · intro d
    cases d with | leaf hp hd => exact ⟨_, hp, hd⟩
  · rintro ⟨_, hp, hd⟩
    exact .leaf hp hd

theorem leaf_transfer {k : Encoding} (hp : plan? r.policy r.caps ctx h = some (.leaf k use)) :
    Body r ctx h w (.leaf use p) ↔ Decodes r.transfer k w p := by
  constructor
  · intro d
    obtain ⟨_, eq, hd⟩ := leaf_inv.mp d
    cases hp.symm.trans eq
    exact hd
  · exact .leaf hp

theorem multipart_inv {kind : MultipartKind} {vs : List (Headers × Content M)} :
    Body r ctx h w (.multipart kind vs) ↔
    ∃ k b p split, plan? r.policy r.caps ctx h = some (.multipart k kind b) ∧
      Decodes r.transfer k w p ∧ MultipartSyntax b p split ∧ Parts r kind.context split.parts vs := by
  constructor
  · intro d
    cases d with | multipart hp hd hs hc => exact ⟨_, _, _, _, hp, hd, hs, hc⟩
  · rintro ⟨_, _, _, _, hp, hd, hs, hc⟩
    exact .multipart hp hd hs hc

theorem encapsulated_inv {m : M} {inner : Headers} {v : Content M} :
    Body r ctx h w (.encapsulated m inner v) ↔
    ∃ k p f, plan? r.policy r.caps ctx h = some (.encapsulated k) ∧ Decodes r.transfer k w p ∧
      MessageFrame (r.embedded false).imf .embedded p f m inner ∧ Body (r.embedded false) .ordinary inner f.payload v := by
  constructor
  · intro d
    cases d with | encapsulated hp hd hm hc => exact ⟨_, _, _, hp, hd, hm, hc⟩
  · rintro ⟨_, _, _, hp, hd, hm, hc⟩
    exact .encapsulated hp hd hm hc

theorem flat_parts (ws : List Octets) (as : List LeafPart) :
    Parts r ctx ws (as.map LeafPart.embed) ↔ List.Forall₂ (LeafPart.Matches r ctx) ws as := by
  induction as generalizing ws with
  | nil =>
    constructor <;> intro d <;> cases d <;> constructor
  | cons a as ih =>
    constructor
    · intro d
      cases d with
      | cons hf hb ht =>
        obtain ⟨k, hp, hd⟩ := leaf_inv.mp hb
        exact .cons ⟨_, k, hf, hp, hd⟩ ((ih _).mp ht)
    · intro d
      cases d with
      | cons ha ht =>
        obtain ⟨f, k, hf, hp, hd⟩ := ha
        exact .cons hf (.leaf hp hd) ((ih _).mpr ht)

end Silmaril.Proofs.Formats.Email.Mime.Entity

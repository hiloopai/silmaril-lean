module

public import Silmaril.Formats.Email.Eml.Projection

public section

namespace Silmaril.Proofs.Formats.Email.Eml

open Silmaril.Formats.Email Silmaril.Formats.Email.Eml

theorem parse_sound {src r} (h : Plain.parse? src = some r) :
    Reads {} src.data.toList (.plain r) := by
  obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact t.property

theorem exact_octets {q src v} (h : Reads q src v) : v.message.frame.wire = src := by
  cases h with
  | plain hm _ _ => exact hm.1
  | mime _ hm => obtain ⟨_, hf, _⟩ := hm; exact hf.2.1.1.1

open Mime Transfer Entity

private theorem strict_decodes {k w p} (h : Decodes .strictWire k w p) :
    Decodes .standard k w p := by
  cases k with
  | base64 => exact h.2
  | quotedPrintable => exact Generated.decodes (form := .text) (k := .quotedPrintable) h
  | sevenBit | eightBit | binary | extension => exact h

/-- Lift a change of transfer relation through both mutually inductive grammars.
In an encapsulated message the reader changes its alphabet, preserving its CTE policy. -/
private theorem body_mono {M : Type} {r : Reader M} {ctx h w v} (d : Body r ctx h w v)
    (t : Receiver) (inc : ∀ {k w p}, Decodes r.transfer k w p → Decodes t k w p) :
    Body { r with transfer := t } ctx h w v := by
  let includes (r : Reader M) := ∀ {k w p}, Decodes r.transfer k w p → Decodes t k w p
  exact Body.rec
    (motive_1 := fun r ctx h w v _ => includes r → Body { r with transfer := t } ctx h w v)
    (motive_2 := fun r ctx ws vs _ => includes r → Parts { r with transfer := t } ctx ws vs)
    (fun plan decode change => .leaf plan (change decode))
    (fun plan _ => .opaque plan)
    (fun plan decode split _ children change => .multipart plan (change decode) split (children change))
    (fun plan decode framed _ inner change => .encapsulated plan (change decode) framed (inner change))
    (fun plan decode framed _ high inner change =>
      .globalMessage plan (change decode) framed (inner change) high)
    (fun plan decode change => .fragment plan (change decode))
    (fun plan decode framed id change => .externalBody plan (change decode) framed id)
    (fun _ => .nil)
    (fun framed _ _ first rest change => .cons framed (first change) (rest change)) d inc

theorem strict_reads_receive {q : Profile} {src v} (h : Reads { q with transfer := .strict } src v) :
    Reads { q with transfer := .receive } src v := by
  cases h with
  | plain hm ok fields => exact .plain hm ok fields
  | mime domain entity =>
    obtain ⟨f, frame, body⟩ := entity
    exact .mime domain ⟨f, frame, body_mono body .standard strict_decodes⟩

end Silmaril.Proofs.Formats.Email.Eml

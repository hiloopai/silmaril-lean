module

public import Silmaril.Formats.Rasl.Defs
import Silmaril.Proofs.Formats.Rasl.Render
import Silmaril.Proofs.Formats.Rasl.Parse
import Silmaril.Formats.Parser.Thms

/-! What a RASL parse returns, what its meaning depends on, and the round trip of the canonical
rendering. -/

@[expose] public section

namespace Silmaril.Formats.Rasl

open Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Rasl.Url (Outcome)

/-- **Soundness.** A successful parse has scheme `rasl` and a host that is the canonical
rendering of its CID. Every hint is valid by its type. -/
theorem parse_ok {input : String} {parsed : Parsed} (h : parse input = .ok parsed) :
    parsed.record.scheme = "rasl".toList ∧ ∃ authority, parsed.record.authority = some authority ∧
      (Cid.codec .dasl).render parsed.cid = String.ofList authority.host :=
  Proofs.Formats.Rasl.parse_ok h

/-- **Meaning ignores the rest.** Two records with the same host and query mean the same:
path, fragment, userinfo, port and the recorded scheme do not matter. -/
theorem interpretRecord_meaning_congr {record record' : Url.Record}
    (host : record.authority.map (·.host) = record'.authority.map (·.host))
    (query : record.query = record'.query) :
    (interpretRecord record).map Parsed.meaning = (interpretRecord record').map Parsed.meaning :=
  Proofs.Formats.Rasl.interpretRecord_meaning_congr host query

/-- **Round trip.** The canonical rendering parses to a record with the CID as host, path `/`,
and the URL's own CID and hints. -/
theorem parse_render (url : RaslUrl) :
    parse url.render = .ok ⟨⟨"rasl".toList,
      some ⟨none, ((Cid.codec .dasl).render url.cid).toList, none⟩, ['/'],
      (match url.hints with
        | [] => none
        | hints => some (renderHints hints)), none⟩, url.cid, url.hints⟩ :=
  Proofs.Formats.Rasl.parse_render url

/-- The meaning of the rendering is the URL. -/
theorem parse_render_meaning (url : RaslUrl) : (parse url.render).map Parsed.meaning = .ok url := by
  rw [parse_render]; rfl

/-- Rendering is injective. -/
theorem render_injective : Function.Injective RaslUrl.render := fun a b same => by
  have := parse_render_meaning a
  rw [same, parse_render_meaning b] at this
  exact (Outcome.ok.inj this).symm

/-- The byte-level parse relation is functional. -/
theorem parseRel_functional : Formats.Parser.Functional parseRel :=
  Formats.Parser.partial_functional _

end Silmaril.Formats.Rasl

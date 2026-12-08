module

public import Silmaril.Formats.Rasl.Fetch.Thms

/-! The spec's retrieval walk-through over a model network, and the same guarantee over an
adversarial one. `berjon.com` answers the well-known URL with a 302, which is followed as if it
were a 307, and then serves the bytes. No network is contacted: `Network` is a relation. -/

@[expose] public section

namespace Silmaril.Formats.Rasl.Examples

open Silmaril.Formats.Cbor.Drisl

/-- Stand-in bytes for `kitten.jpg`. -/
def kittenBytes : List UInt8 := [0x6B, 0x69, 0x74, 0x74, 0x65, 0x6E]

/-- Their raw DASL CID. -/
abbrev kittenCid : Cid .dasl := rawCid kittenBytes

theorem berjon_valid :
    Host.verdict ['b', 'e', 'r', 'j', 'o', 'n', '.', 'c', 'o', 'm'] = .valid := by decide +kernel

def berjon : Hint := ⟨['b', 'e', 'r', 'j', 'o', 'n', '.', 'c', 'o', 'm'], berjon_valid⟩

/-- A server that redirects the well-known URL to the published file (with a 302), and serves
the file. -/
def publisher : Network := fun _ url response =>
  (url = wellKnownUrl berjon kittenCid ∧
      response = .redirect 302 "https://berjon.com/kitten.jpg") ∨
    (url = "https://berjon.com/kitten.jpg" ∧ response = .body kittenBytes)

/-- The walk-through: following the redirect, the bytes are retrieved and verified. -/
theorem publisher_fetch :
    Fetch publisher kittenCid [berjon] ⟨kittenBytes, "application/octet-stream"⟩ :=
  have redirect : publisher .get (wellKnownUrl berjon kittenCid)
      (.redirect 302 "https://berjon.com/kitten.jpg") := Or.inl ⟨rfl, rfl⟩
  have file : publisher .get "https://berjon.com/kitten.jpg" (.body kittenBytes) :=
    Or.inr ⟨rfl, rfl⟩
  have reach : publisher.Reaches .get (wellKnownUrl berjon kittenCid) kittenBytes :=
    .redirect redirect (by decide) (by decide) (.body file)
  have ok : verifies kittenCid kittenBytes = true := verifies_rawCid kittenBytes
  .mk (List.mem_singleton_self _) reach ok

/-- Over any network, even one controlled by an adversary, anything retrieved for `kittenCid`
has the SHA-256 digest of the published bytes. -/
theorem adversary (net : Network) (hints : List Hint) (result : Retrieved)
    (h : Fetch net kittenCid hints result) :
    Crypto.SHA256.digest result.data = Crypto.SHA256.digest kittenBytes := by
  have := Fetch.digest_eq h publisher_fetch
  exact this

end Silmaril.Formats.Rasl.Examples

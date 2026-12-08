module

public import Silmaril.Formats.Rasl.Defs
public import Silmaril.Formats.Atproto.Blob.Defs

/-!
# RASL retrieval, abstractly

"Fetching RASL" (`dasl-rasl`) is an *optional* HTTP method. "A user agent may retrieve a CID in
whichever way it prefers." This module models its observable contract and performs no I/O.

* **Requests** (`Request`) carry a method, `GET` or `HEAD`, a hint and the CID. Hints "may be from
  the URL or from elsewhere", so every definition takes an arbitrary hint list. A request has no
  cookie, credential or content-negotiation field, so the statelessness the spec requires holds
  by construction. Its URL is `https://` + hint + `/.well-known/rasl/` + CID (`Request.url`).
* **The network is untrusted.** A `Network` is any relation from a method and URL to responses:
  a body, a redirect or an error. It may lie, disagree with itself or never answer. Redirects
  are followed (`Network.Reaches`). The spec says a non-307 redirect is treated "as if it had
  been a 307", so every 3xx keeps the method. Relative `Location` resolution and loop limits are
  host behaviour and are left to the relation.
* **Prioritisation** ("entirely up to the implementation") is not modelled. `Fetch` is the set of
  all results some order of requests could produce.
* **Verification.** RASL produces a CID for the retrieved data and compares it with the requested
  one. The data's CID uses the requested CID's codec (raw `0x55` or DRISL `0x71`), SHA-256 and a
  32-byte digest (`cidOf`). Whether DRISL-codec data is well-formed DRISL is another layer's
  question and is not checked here.
* **Media type.** The result is always `application/octet-stream` (`Retrieved`).

The guarantee is about **returned bodies**. `Fetch` admits data only from `GET` responses. A
`HEAD` response has no content to verify, so a `HEAD` request (`Method.head`) can be
represented, but no data guarantee is stated for it.
-/

@[expose] public section

namespace Silmaril.Formats.Rasl

open Silmaril.Formats.Cbor.Drisl

/-- The request methods RASL allows. -/
inductive Method where
  | get
  | head
  deriving DecidableEq, Repr

/-- A RASL request: a method, a hint and the CID. Nothing else can be set, so a request is
stateless and does no content negotiation. -/
structure Request where
  method : Method
  hint : Hint
  cid : Cid .dasl
  deriving DecidableEq

/-- The well-known URL for a hint and a CID. -/
def wellKnownUrl (hint : Hint) (cid : Cid .dasl) : String :=
  "https://" ++ String.ofList hint.val ++ "/.well-known/rasl/" ++ (Cid.codec .dasl).render cid

/-- The request URL: `https://` + hint + `/.well-known/rasl/` + CID. -/
def Request.url (request : Request) : String := wellKnownUrl request.hint request.cid

/-- The requests for a CID and hints, one per hint and method. -/
def requests (method : Method) (cid : Cid .dasl) (hints : List Hint) : List Request :=
  hints.map (fun hint => ⟨method, hint, cid⟩)

/-- One HTTP response, as RASL observes it. -/
inductive Response where
  | body (bytes : List UInt8)
  | redirect (status : Nat) (location : String)
  | error
  deriving DecidableEq, Repr

/-- An untrusted network: any relation between a method and URL and the responses it may give. -/
abbrev Network := Method → String → Response → Prop

/-- A request reaches a body after following redirects. Every 3xx is treated as a 307, so the
method is kept. -/
inductive Network.Reaches (net : Network) : Method → String → List UInt8 → Prop
  | body {method url bytes} : net method url (.body bytes) → Network.Reaches net method url bytes
  | redirect {method url status location bytes} :
      net method url (.redirect status location) → 300 ≤ status → status < 400 →
      Network.Reaches net method location bytes → Network.Reaches net method url bytes

/-- The codec byte of a DASL CID (`0x55` raw, `0x71` DRISL). -/
def cidCodecByte (cid : Cid .dasl) : UInt8 := cid.val.getD 1 0

/-- The binary DASL CID of data under a codec: version 1, the codec, SHA-256, 32 bytes. -/
def cidOf (codec : UInt8) (data : List UInt8) : List UInt8 :=
  [0x01, codec, 0x12, 0x20] ++ Crypto.SHA256.digest data

/-- The raw-codec DASL CID of data. -/
def rawCid (data : List UInt8) : Cid .dasl :=
  ⟨cidOf 0x55 data, by
    simp [CidProfile.accepts, cidOk, cidOf, LinkRule.dasl, Crypto.SHA256.digest_length]⟩

/-- The data's CID, under the requested CID's codec, is the requested CID. -/
def verifies (cid : Cid .dasl) (data : List UInt8) : Bool :=
  cidOf (cidCodecByte cid) data == cid.val

/-- What RASL retrieval returns: the data, and the media type it is given. -/
structure Retrieved where
  data : List UInt8
  mediaType : String := "application/octet-stream"
  deriving DecidableEq, Repr

/-- **Fetch** (steps 2 to 8): `GET` some hint's well-known URL, follow redirects, check the CID,
and return the data as `application/octet-stream`. When no request succeeds, the set is empty,
which is the spec's failure. -/
inductive Fetch (net : Network) (cid : Cid .dasl) (hints : List Hint) : Retrieved → Prop
  | mk {hint data} : hint ∈ hints → net.Reaches .get (wellKnownUrl hint cid) data →
      verifies cid data = true → Fetch net cid hints ⟨data, "application/octet-stream"⟩

/-- **Fetch a RASL URL**: parse it, then `Fetch` with the URL's hints and any others. -/
def FetchUrl (net : Network) (input : String) (extraHints : List Hint) (result : Retrieved) :
    Prop :=
  ∃ parsed, parse input = .ok parsed ∧ Fetch net parsed.cid (parsed.hints ++ extraHints) result

/-! ## AT Protocol blobs -/

/-- The RASL URL of an AT Protocol blob reference with DASL CIDs, given hints. -/
def blobUrl (blob : Formats.Atproto.BlobRef (Cid .dasl)) (hints : List Hint) :
    RaslUrl :=
  ⟨blob.ref, hints⟩

end Silmaril.Formats.Rasl

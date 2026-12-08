module

meta import Silmaril.Formats.Rasl.Fetch.Defs

/-! Fixtures for RASL URLs, checked when this module builds. They cover:

* the examples of `dasl-rasl`, verbatim: the URL with two hints, the URL with one hint, and its
  well-known request URL;
* the general URL syntax of the bounded WHATWG profile: preprocessing, scheme case, a missing
  `//`, userinfo, ports, opaque hosts, and the `\` that is not a delimiter in non-special URLs.
  These were cross-checked against Node.js 26's WHATWG `URL`;
* the RASL interpretation: CID case and percent-encoding, non-DASL CIDs, IPv6 hosts, ignored paths
  and fragments, and form-decoded hint names;
* `https` host validity: domains, IPv4 and IPv6 strings, `CheckHyphens`, DNS lengths, ends in a
  number, ports, and the `unsupported` cases (Punycode, trailing dot, non-ASCII);
* rejection of other schemes and of relative references. -/

meta section

namespace Silmaril.Formats.Rasl.Conformance

open Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Rasl

/-- The CID of the spec's examples (`kitten.jpg`). -/
def kitten : String := "bafkreifn5yxi7nkftsn46b6x26grda57ict7md2xuvfbsgkiahe2e7vnq4"

/-- The hints of a successful parse. -/
def hintsOf (input : String) : Option (List String) :=
  match parse input with
  | .ok parsed => some (parsed.hints.map (fun hint => String.ofList hint.val))
  | _ => none

/-- The hints of `rasl://<kitten>/?hint=<value>`. -/
def hintOf (value : String) : Option (List String) := hintsOf s!"rasl://{kitten}/?hint={value}"

def fails (input : String) (reason : Failure) : Bool := parse input == .failure reason

def unsupportedHint (value : String) (reason : Host.Unsupported) : Bool :=
  match parse s!"rasl://{kitten}/?hint={value}" with
  | .unsupported (.hint _ r) => r == reason
  | _ => false

/-- The meaning of a successful parse, rendered canonically. -/
def canonical (input : String) : Option String :=
  match parse input with
  | .ok parsed => some parsed.meaning.render
  | _ => none

/-! ## The specification's examples -/

def example1 : String := s!"rasl://{kitten}/?hint=berjon.com&hint=bsky.app"
def example2 : String := s!"rasl://{kitten}/?hint=berjon.com"

#guard hintsOf example1 = some ["berjon.com", "bsky.app"]
#guard hintsOf example2 = some ["berjon.com"]
-- Both examples are already canonical.
#guard canonical example1 = some example1
#guard canonical example2 = some example2
-- The CID is raw (`0x55`), SHA-256, 32 bytes.
#guard ((Cid.codec .dasl).read? kitten).map (fun cid => cid.val.take 4) = some [0x01, 0x55, 0x12, 0x20]
-- "A client can retrieve it by constructing a request to this URL".
#guard (match parse example2 with
  | .ok parsed => parsed.hints.map (fun hint => wellKnownUrl hint parsed.cid)
  | _ => []) = [s!"https://berjon.com/.well-known/rasl/{kitten}"]

/-! ## General URL syntax (bounded WHATWG profile) -/

-- Scheme names are case-insensitive; leading and trailing spaces and inner tabs are removed.
#guard hintsOf s!"RASL://{kitten}" = some []
#guard hintsOf s!"  rasl://{kitten}/\t?hint=a.b \n" = some ["a.b"]
#guard hintsOf s!"rasl://ba\tfk{kitten.drop 4}/" = some []
-- Userinfo and ports are general URL syntax; RASL keeps them and gives them no meaning.
#guard hintsOf s!"rasl://user:pw@{kitten}:8080/" = some []
#guard hintsOf s!"rasl://@{kitten}/" = some []
#guard fails s!"rasl://{kitten}:65536/" (.url .invalidPort)
#guard fails s!"rasl://{kitten}:80x/" (.url .invalidPort)
#guard fails "rasl://user@/" (.url .hostMissing)
#guard fails "rasl://:80/" (.url .hostMissing)
-- `\` is not a delimiter in a non-special URL: it is a forbidden host code point.
#guard fails s!"rasl://{kitten}\\x" (.url .forbiddenHostCodePoint)
#guard fails "rasl://a b/" (.url .forbiddenHostCodePoint)
-- Relative references have no base URL to resolve against.
#guard fails s!"//{kitten}/" (.url .noScheme)
#guard fails s!"{kitten}" (.url .noScheme)

/-! ## The RASL interpretation -/

-- The host must be a DASL CID string. Non-special hosts are opaque: no lowercasing, no
-- percent-decoding.
#guard fails s!"rasl://{kitten.toUpper}/" .hostNotCid
#guard fails s!"rasl://%62{kitten.drop 1}/" .hostNotCid
#guard fails "rasl://[::1]/" .hostNotCid
#guard fails "rasl:///" .hostNotCid
-- A CIDv1 that is not a DASL CID (dag-pb, `0x70`).
#guard fails "rasl://bafybeigdyrzt5sfp7udm7hu76uh7y26nf3efuylqabf3oclgtqy55fbzdi/" .hostNotCid
-- No `//`: no host.
#guard fails s!"rasl:{kitten}" .noHost
#guard fails s!"rasl:/{kitten}" .noHost
-- Paths and fragments are ignored; meaning is unchanged.
#guard canonical s!"rasl://{kitten}/a/../b?hint=berjon.com#top" = some example2
#guard canonical s!"rasl://{kitten}?hint=berjon.com" = some example2
-- Hint names are form-decoded and compared exactly; other names and empty sequences are skipped.
#guard hintsOf s!"rasl://{kitten}/?h%69nt=a.b&&HINT=c.d&hints=e.f&x=1&hint=g.h" = some ["a.b", "g.h"]
-- Values are form-decoded too: `%2E` is `.`, `+` is a space (invalid in a host).
#guard hintOf "berjon%2Ecom" = some ["berjon.com"]
#guard hintOf "a+b" = some []

/-! ## Valid `https` host strings -/

#guard hintOf "Berjon.COM" = some ["Berjon.COM"]
#guard hintOf "localhost" = some ["localhost"]
#guard hintOf "1.2.3.4" = some ["1.2.3.4"]
#guard hintOf "0.0.0.0" = some ["0.0.0.0"]
#guard hintOf "[::1]" = some ["[::1]"]
#guard hintOf "[2001:db8::8:800:200c:417a]" = some ["[2001:db8::8:800:200c:417a]"]
#guard hintOf "[1:2:3:4:5:6:7:8]" = some ["[1:2:3:4:5:6:7:8]"]
#guard hintOf "[::ffff:192.0.2.1]" = some ["[::ffff:192.0.2.1]"]
#guard hintOf "foo.0xg" = some ["foo.0xg"]
-- Invalid values are dropped.
#guard hintOf "berjon.com:8443" = some []
#guard hintOf "" = some []
#guard hintOf "a..b" = some []
#guard hintOf "a_b.com" = some []
#guard hintOf "-a.com" = some []
#guard hintOf "a-.com" = some []
#guard hintOf "ab--cd.com" = some []
#guard hintOf (String.ofList (List.replicate 64 'a') ++ ".com") = some []
#guard hintOf (String.intercalate "." (List.replicate 64 "abc")) = some []
#guard hintOf "1.2.3.04" = some []
#guard hintOf "256.1.1.1" = some []
#guard hintOf "1.2.3" = some []
#guard hintOf "foo.123" = some []
#guard hintOf "foo.0x1F" = some []
#guard hintOf "[::01]" = some []
#guard hintOf "[1::2::3]" = some []
#guard hintOf "[1:2:3:4:5:6:7:8:9]" = some []
#guard hintOf "[::1" = some []
#guard hintOf "%FF" = some []
-- Undecided values make the whole parse unsupported.
#guard unsupportedHint "xn--53h.example" .punycodeLabel
#guard unsupportedHint "XN--53H.example" .punycodeLabel
#guard unsupportedHint "example.com." .trailingDot
#guard unsupportedHint "%E2%98%95.example" .nonAscii
-- A definite error wins over an undecided label.
#guard hintOf "xn--53h.example.123" = some []

-- A valid AT Protocol handle is not always a valid host (`Host.verdict_handle`).
#guard Formats.Atproto.Handle.valid "ab--cd.bsky.social".toList
#guard Host.verdict "ab--cd.bsky.social".toList = .invalid
#guard Host.verdict "alice.bsky.social".toList = .valid

/-! ## Dispatch -/

#guard (match parse s!"https://{kitten}/" with
  | .unsupported (.scheme name) => name == "https".toList
  | _ => false)
#guard (match parse s!"ipfs://{kitten}/" with
  | .unsupported (.scheme name) => name == "ipfs".toList
  | _ => false)

end Silmaril.Formats.Rasl.Conformance

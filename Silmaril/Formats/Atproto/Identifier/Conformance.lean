module

meta import Silmaril.Formats.Atproto.Identifier.Defs
meta import Silmaril.Formats.Atproto.Identifier.Vectors

/-! Every positive and negative interop vector (`Vectors`) and the examples of the pinned
specs, checked when this module is built. One NSID vector conflicts with the spec text and is
checked as rejected instead (`nsidAuthorityOver253`). AT URI vectors use the restricted (Lexicon) syntax,
which is what the upstream files test. -/

meta section

namespace Silmaril.Formats.Atproto.Conformance

open Silmaril.Formats.Atproto Silmaril.Formats.Atproto.Vectors

def accepts (check : List Char → Bool) (valid invalid : List String) : Bool :=
  valid.all (fun s => check s.toList) && invalid.all (fun s => !check s.toList)

/-- The first misclassified vector, for a readable failure. -/
def firstMiss (check : List Char → Bool) (valid invalid : List String) : Option String :=
  (valid.find? (fun s => !check s.toList)).orElse fun _ => invalid.find? (fun s => check s.toList)

def atIdentifier (s : List Char) : Bool := (AtIdentifier.parse? (String.ofList s)).isSome
def atUri (s : List Char) : Bool := AtUri.valid (String.ofList s)

/-- The one vector where the files and the spec disagree. `nsid_syntax_valid.txt` lists a
287-character NSID whose domain authority has 283 characters, but `atproto-nsid` limits the
authority to "at most 253 characters (including periods)". The upstream README says that "if there
are conflicts or ambiguity between these test files and the specs, the specs are the authority",
so `Nsid.valid` follows the spec and rejects it. -/
def nsidAuthorityOver253 : String :=
  "com." ++ String.intercalate "." (List.replicate 40 "middle") ++ ".foo"

#guard nsidAuthorityOver253 ∈ nsid_valid
#guard nsidAuthorityOver253.length = 287
#guard !Nsid.valid nsidAuthorityOver253.toList
#guard firstMiss Nsid.valid (nsid_valid.filter (· != nsidAuthorityOver253)) nsid_invalid = none
#guard firstMiss RecordKey.valid recordkey_valid recordkey_invalid = none
#guard firstMiss Tid.valid tid_valid tid_invalid = none
#guard firstMiss Did.valid did_valid did_invalid = none
#guard firstMiss Handle.valid handle_valid handle_invalid = none
#guard firstMiss atIdentifier atidentifier_valid atidentifier_invalid = none
#guard firstMiss atUri aturi_valid aturi_invalid = none

/-! Spec examples (`atproto-nsid`, `atproto-record-key`, `atproto-did`, `atproto-handle`,
`atproto-at-uri`, "Examples"). -/

#guard accepts Nsid.valid
  ["com.example.fooBar", "net.users.bob.ping", "a-0.b-1.c", "a.b.c", "com.example.fooBarV2", "cn.8.lex.stuff"]
  ["com.exa💩ple.thing", "com.example", "com.example.3"]
#guard accepts RecordKey.valid
  ["3jui7kd54zh2y", "self", "example.com", "~1.2-3_", "dHJ1ZQ", "pre:fix", "_"]
  ["alpha/beta", ".", "..", "#extra", "@handle", "any space", "any+space", "number[3]", "number(3)",
    "\"quote\"", "dHJ1ZQ=="]
#guard accepts Did.valid
  ["did:plc:ewvi7nxzyoun6zhxrhs64oiz", "did:web:user.example.com", "did:method:val:two", "did:m:v",
    "did:method::::val", "did:method:-:_:.", "did:key:zQ3shZc2QzApp2oymGvQbzP8eKheVshBHbU4ZYjeXqwSKEn6N"]
  ["did:METHOD:val", "did:m123:val", "DID:method:val", "did:method:", "did:method:val/two",
    "did:method:val?two", "did:method:val#two"]
#guard accepts Handle.valid
  ["jay.bsky.social", "8.cn", "name.t--t", "XX.LCS.MIT.EDU", "a.co", "xn--notarealidn.com",
    "xn--fiqa61au8b7zsevnm8ak20mc4a87e.xn--fiqs8s", "xn--ls8h.test", "example.t",
    "2gzyxa5ihm7nsggfxnu52rck2vv4rvmdlkiu3zzui5du4xyclen53wid.onion", "laptop.local", "blah.arpa"]
  ["jo@hn.test", "💩.test", "john..test", "xn--bcher-.tld", "john.0", "cn.8", "www.masełkowski.pl.com",
    "org", "name.org."]
#guard accepts atUri
  ["at://foo.com/com.example.foo/123",
    "at://did:plc:ewvi7nxzyoun6zhxrhs64oiz/app.bsky.actor.profile/self",
    "at://did:plc:6msi3pj7krzih5qxqtryxlzw/com.atproto.lexicon.schema/com.atproto.lexicon.schema"]
  -- Valid only in the full syntax, then invalid in both.
  ["at://foo.com/example/123", "at://computer", "at://example.com:3000",
    "at://foo.com/", "at://user:pass@foo.com"]

/-! Static policy, separate from syntax (`atproto-handle`, "valid syntax, but must always fail
resolution"; `atproto-did`, "unsupported DID method"). -/

def handlePolicy (s : String) : Option Bool :=
  if h : Handle.valid s.toList = true then some (Handle.disallowedTld ⟨s, h⟩) else none

#guard handlePolicy "2gzyxa5ihm7nsggfxnu52rck2vv4rvmdlkiu3zzui5du4xyclen53wid.onion" = some true
#guard handlePolicy "laptop.local" = some true
#guard handlePolicy "blah.arpa" = some true
#guard handlePolicy "Laptop.LOCAL" = some true
#guard handlePolicy "jay.bsky.social" = some false
#guard handlePolicy "john.test" = some false

def didPolicy (s : String) : Option Bool :=
  if h : Did.valid s.toList = true then some (Did.blessedMethod ⟨s, h⟩) else none

#guard didPolicy "did:plc:ewvi7nxzyoun6zhxrhs64oiz" = some true
#guard didPolicy "did:web:user.example.com" = some true
#guard didPolicy "did:method:val:two" = some false
#guard didPolicy "did:key:zQ3shZc2QzApp2oymGvQbzP8eKheVshBHbU4ZYjeXqwSKEn6N" = some false

/-! Components, rendering and normalization. -/

#guard (AtUri.parse? "at://did:plc:ewvi7nxzyoun6zhxrhs64oiz/app.bsky.actor.profile/self").map
  (fun uri => (uri.path.segments, uri.render)) =
  some (["app.bsky.actor.profile", "self"], "at://did:plc:ewvi7nxzyoun6zhxrhs64oiz/app.bsky.actor.profile/self")

def nsidParts (s : String) : Option (List String × String × String) :=
  if h : Nsid.valid s.toList = true then
    let nsid : Nsid := ⟨s, h⟩
    some (nsid.authority, nsid.name, nsid.authorityDomain)
  else none

#guard nsidParts "com.example.fooBar" = some (["com", "example"], "fooBar", "example.com")
#guard nsidParts "com.atproto.sync.getRecord" = some (["com", "atproto", "sync"], "getRecord", "sync.atproto.com")

def didParts (s : String) : Option (String × String) :=
  if h : Did.valid s.toList = true then some (Did.method ⟨s, h⟩, Did.identifier ⟨s, h⟩) else none

#guard didParts "did:web:localhost%3A1234" = some ("web", "localhost%3A1234")
#guard didParts "did:method::::val" = some ("method", ":::val")

#guard Handle.normalizeChars "XX.LCS.MIT.EDU".toList = "xx.lcs.mit.edu".toList
#guard Nsid.normalizeChars "COM.Example.fooBar".toList = "com.example.fooBar".toList
#guard (AtUri.parse? "at://Foo.COM/Com.Example.fooBar/Self").map AtUri.normalized = some false
#guard (AtUri.parse? "at://foo.com/com.example.fooBar/Self").map AtUri.normalized = some true

end Silmaril.Formats.Atproto.Conformance

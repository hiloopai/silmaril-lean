module

public import Silmaril.Formats.Dasl.Fisl.Thms
public meta import Silmaril.Formats.Dasl.Fisl.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.Fisl

def exampleJson : String :=
  "{\"locations\":[{\"publisher\":\"did:example:alice\",\"addrs\":[{\"url\":\"https://example.com/blob\"}],\"size\":42}]}"

#guard (parseJson? exampleJson).isSome = true
#guard (parseJson? "{\"locations\":[]}") = some []
#guard (parseJson? "{\"locations\":[{\"addrs\":[]}]}") = none
#guard (parseJsonl? "") = some []
#guard (parseJsonl? "{\"addrs\":[{\"url\":\"https://example.com\"}]}\n").isSome = true
#guard (parseJsonl? "{\"addrs\":[{\"url\":\"https://example.com\"}]}") = none
#guard (parseJsonl? "{\"addrs\":[{\"url\":\"https://example.com\"}]}\n\n").isSome = false

def kittenCid : String := "bafkreifn5yxi7nkftsn46b6x26grda57ict7md2xuvfbsgkiahe2e7vnq4"

#guard (parseLookupPath? s!"/routing/locations/{kittenCid}/json").map LookupRequest.format = some .json
#guard (parseLookupPath? s!"/routing/locations/{kittenCid}/jsonl").map LookupRequest.format = some .jsonl
#guard (parseLookupPath? s!"/routing/locations/{kittenCid}") = none
#guard (parseLookupPath? "/routing/locations/not-a-cid/json") = none

end Silmaril.Formats.Dasl.Fisl

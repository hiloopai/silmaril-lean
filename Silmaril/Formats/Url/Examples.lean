module

public meta import Silmaril.Formats.Url.Defs
import Silmaril.Formats.Url.Thms

namespace Silmaril.Formats.Url

def chars (s : String) : List Char := s.toList

#guard Outcome.isOk (parse (chars "https://example.com/a?x=1#f"))
#guard Outcome.isOk (parse (chars "  FOO://EXAMPLE.COM/a  "))
#guard Outcome.isOk (parse (chars "file:///tmp/a"))
#guard Outcome.isOk (parse (chars "mailto:alice@example.com"))
#guard Outcome.isFailure (parse (chars "//example.com/a"))
#guard Outcome.isFailure (parse (chars "foo://user@/"))
#guard (parse (chars "https://example.com:65536/") == .failure .portOutOfRange)
#guard (parse (chars "foo://example.com:80x/") == .failure .invalidPort)
#guard (parse (chars "foo://example.com\\x") == .failure .forbiddenHostCodePoint)
#guard (parse (chars "https://EXAMPLE.COM/a")).map (fun r => r.scheme) = .ok "https".toList
#guard (parse (chars "https://example.com/a?x=hello world")).map (fun r => r.query) =
  .ok (some "x=hello%20world".toList)
#guard (parse (chars "foo:?q=\"é")).map (fun r => r.query) =
  .ok (some "q=%22%C3%A9".toList)

def base : Record := match parse (chars "https://example.com/a/b") with
  | .ok value => value
  | _ => ⟨[], none, .opaque [], none, none⟩

#guard Outcome.isOk (mergeRelative base (chars "../c"))
#guard Outcome.isOk (parseBytes "https://example.com/".toUTF8.toList)

end Silmaril.Formats.Url

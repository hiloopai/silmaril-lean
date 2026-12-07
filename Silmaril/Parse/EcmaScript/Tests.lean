module

import Silmaril.Parse.EcmaScript.Thms
meta import Silmaril.Parse.EcmaScript.Defs

namespace Silmaril.Parse.EcmaScript

#guard (parseModule? "import \"/.well-known/web-tiles/data.js\";".toUTF8.data.toList).isSome
#guard (parseModule? "const api = await import(\"/.well-known/web-tiles/data.js\");".toUTF8.data.toList).isSome
#guard match parseModule? "const api = await import(\"/.well-known/web-tiles/data.js\");".toUTF8.data.toList with
  | some ⟨[.statement (.variable .const "api" (.await (.dynamicImport "/.well-known/web-tiles/data.js")))]⟩ => true
  | _ => false
#guard match parseModule? "import { protocolApi as api } from \"/.well-known/web-tiles/data.js\";".toUTF8.data.toList with
  | some ⟨[.import_ ⟨none, [("protocolApi", "api")], "/.well-known/web-tiles/data.js"⟩]⟩ => true
  | _ => false
#guard (parseScript? "const x = api.value(); x.next();".toUTF8.data.toList).isSome
#guard (parseModule? "const api = await import(\"/x.js\"); // comment\napi.ready();".toUTF8.data.toList).isSome
#guard (parseModule? "const api = await import(\"/x.js\"); /* comment */ api.ready();".toUTF8.data.toList).isSome

#guard (parseModule? "const api = await import(\"/x.js\")".toUTF8.data.toList).isNone
#guard (parseModule? "const api = await import(\"/x.js);".toUTF8.data.toList).isNone
#guard (parseModule? "const api = await import(\"/x.js\");".toUTF8.data.toList).isSome
#guard (parseModule? "const api = await import(\"/x.js\", { with: \"json\" });".toUTF8.data.toList).isNone
#guard (parseModule? "export { api };".toUTF8.data.toList).isNone
#guard (parseScript? "import \"/.well-known/web-tiles/cats.js\";".toUTF8.data.toList).isNone
#guard (parseModule? "const café = 1;".toUTF8.data.toList).isNone
#guard (parseModule? [0xFF]).isNone

end Silmaril.Parse.EcmaScript

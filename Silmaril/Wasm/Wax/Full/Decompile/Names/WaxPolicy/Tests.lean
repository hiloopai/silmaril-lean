module

import Silmaril.Wasm.Wax.Full.Decompile.Names.WaxPolicy.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Names.WaxPolicy.Thms

/-! # Fixtures for the Wax identifier policy -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Names.WaxPolicyTests

meta section

def src (s : String) : Request := { source := some s }

-- Unicode identifiers (XID) are kept.
#guard assign Policy.wax .regular [] "f" [src "größe", src "日本", src "λ", src "a·b"] ==
  ["größe", "日本", "λ", "a·b"]
-- Not identifiers: an emoji, a leading digit, a lone `_`, a leading combining mark, a space.
#guard assign Policy.wax .regular [] "f" [src "🙂", src "1a", src "_", src "́a", src "a b"] ==
  ["f", "f_2", "f_3", "f_4", "f_5"]
-- Keywords are suffixed; a Unicode name is suffixed the same way.
#guard assign Policy.wax .regular [] "f" [src "match", src "größe", src "größe"] ==
  ["match_2", "größe", "größe_2"]
-- Labels keep a valid Unicode source name; sanitization only applies to invalid ones.
#guard (LabelStack.push Policy.wax [] (some "äußere")).1 == "äußere"
#guard (LabelStack.push Policy.wax [] (some "x-y")).1 == "x_y"

end

end Silmaril.Wasm.Wax.Full.Decompile.Names.WaxPolicyTests

module

import Silmaril.Formats.JsonSchema.Uri.Defs

/-! The reference resolution examples of RFC 3986 §5.4 (base `http://a/b/c/d;p?q`), checked by
the kernel. §5.4.2 `http:g` is the strict reading. -/

namespace Silmaril.Formats.JsonSchema.Uri

private def r (ref : String) : String := (resolveUri "http://a/b/c/d;p?q" ref).render

/-! ## §5.4.1 Normal examples -/

example : r "g:h" = "g:h" := by decide +kernel
example : r "g" = "http://a/b/c/g" := by decide +kernel
example : r "./g" = "http://a/b/c/g" := by decide +kernel
example : r "g/" = "http://a/b/c/g/" := by decide +kernel
example : r "/g" = "http://a/g" := by decide +kernel
example : r "//g" = "http://g" := by decide +kernel
example : r "?y" = "http://a/b/c/d;p?y" := by decide +kernel
example : r "g?y" = "http://a/b/c/g?y" := by decide +kernel
example : r "#s" = "http://a/b/c/d;p?q#s" := by decide +kernel
example : r "g#s" = "http://a/b/c/g#s" := by decide +kernel
example : r "g?y#s" = "http://a/b/c/g?y#s" := by decide +kernel
example : r ";x" = "http://a/b/c/;x" := by decide +kernel
example : r "g;x" = "http://a/b/c/g;x" := by decide +kernel
example : r "g;x?y#s" = "http://a/b/c/g;x?y#s" := by decide +kernel
example : r "" = "http://a/b/c/d;p?q" := by decide +kernel
example : r "." = "http://a/b/c/" := by decide +kernel
example : r "./" = "http://a/b/c/" := by decide +kernel
example : r ".." = "http://a/b/" := by decide +kernel
example : r "../" = "http://a/b/" := by decide +kernel
example : r "../g" = "http://a/b/g" := by decide +kernel
example : r "../.." = "http://a/" := by decide +kernel
example : r "../../" = "http://a/" := by decide +kernel
example : r "../../g" = "http://a/g" := by decide +kernel

/-! ## §5.4.2 Abnormal examples -/

example : r "../../../g" = "http://a/g" := by decide +kernel
example : r "../../../../g" = "http://a/g" := by decide +kernel
example : r "/./g" = "http://a/g" := by decide +kernel
example : r "/../g" = "http://a/g" := by decide +kernel
example : r "g." = "http://a/b/c/g." := by decide +kernel
example : r ".g" = "http://a/b/c/.g" := by decide +kernel
example : r "g.." = "http://a/b/c/g.." := by decide +kernel
example : r "..g" = "http://a/b/c/..g" := by decide +kernel
example : r "./../g" = "http://a/b/g" := by decide +kernel
example : r "./g/." = "http://a/b/c/g/" := by decide +kernel
example : r "g/./h" = "http://a/b/c/g/h" := by decide +kernel
example : r "g/../h" = "http://a/b/c/h" := by decide +kernel
example : r "g;x=1/./y" = "http://a/b/c/g;x=1/y" := by decide +kernel
example : r "g;x=1/../y" = "http://a/b/c/y" := by decide +kernel
example : r "g?y/./x" = "http://a/b/c/g?y/./x" := by decide +kernel
example : r "g?y/../x" = "http://a/b/c/g?y/../x" := by decide +kernel
example : r "g#s/./x" = "http://a/b/c/g#s/./x" := by decide +kernel
example : r "g#s/../x" = "http://a/b/c/g#s/../x" := by decide +kernel
example : r "http:g" = "http:g" := by decide +kernel

/-! ## JSON Schema identifiers -/

example : (resolveUri "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed" "#/$defs/bar").render =
    "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed#/$defs/bar" := by decide +kernel
example : (resolveUri "http://localhost:1234/draft2020-12/tree" "node").render =
    "http://localhost:1234/draft2020-12/node" := by decide +kernel

end Silmaril.Formats.JsonSchema.Uri

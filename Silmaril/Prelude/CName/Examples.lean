module

public import Silmaril.Prelude.CName.Derive
import Silmaril.Prelude.LibC.Defs

/-! Local declarations for glibc with the GNU feature set. -/

namespace Silmaril.CName.Examples

private inductive Source where
  | stream | signal | mask

local instance (x : Source) : HasCName x where
  decl := match x with
    | .stream => .struct (.named "_IO_FILE") (some "FILE")
    | .signal => .union (.named "sigval") (some "sigval_t")
    | .mask => .struct .anonymous (some "sigset_t")

local instance : HasCName LibC.FILE := ⟨cNameOf Source.stream⟩
local instance : HasCName LibC.Sigval := ⟨cNameOf Source.signal⟩
local instance : Agrees LibC.FILE Source.stream := ⟨rfl⟩

example : cNameOf LibC.FILE = cNameOf Source.stream := Agrees.eq
example : (cNameOf Source.mask).tag = .anonymous := rfl
example : (cNameOf LibC.Sigval).typedef? = some "sigval_t" := rfl
example : ¬ Agrees LibC.FILE Source.signal := fun h => by cases h.eq

#check_failure (inferInstance : Agrees LibC.Sigval Source.signal)
#check_failure cNameOf LibC.FilePtr
#check_failure cNameOf (Source.stream, Source.signal)
#check_failure cNameOf Source

-- Exercise the exported syntax category, parser and expression construction together.
open Lean in
local elab "testNames" kind:ident "[" opts:cNameOption,* "]" : term => do
  let d ← Derive.parse (opts.getElems.map (·.raw)) (kind.getId == `union)
  return toExpr d

example : testNames struct [] = none := rfl
example : testNames struct [c_typedef = "FILE", c_tag = "_IO_FILE"] =
    some (cNameOf LibC.FILE) := rfl
example : testNames union [c_tag = "sigval", c_typedef = "sigval_t"] =
    some (cNameOf LibC.Sigval) := rfl
example : testNames struct [c_typedef = "sigset_t"] =
    some (.struct .unknown (some "sigset_t")) := rfl
example : testNames struct [c_anonymous, c_typedef = "sigset_t"] =
    some (cNameOf Source.mask) := rfl
example : testNames union [c_anonymous] = some (.union .anonymous none) := rfl
example : testNames struct [c_tag = "timespec"] = some (.struct (.named "timespec") none) := rfl

#check_failure testNames union [c_tag = "U", c_anonymous]
#check_failure testNames union [c_anonymous, c_tag = "U"]
#check_failure testNames union [c_tag = "U", c_tag = "U"]
#check_failure testNames union [c_anonymous, c_anonymous]
#check_failure testNames struct [c_typedef = "S", c_typedef = "S"]
#check_failure testNames struct [c_tag = ""]
#check_failure testNames struct [c_typedef = ""]

end Silmaril.CName.Examples

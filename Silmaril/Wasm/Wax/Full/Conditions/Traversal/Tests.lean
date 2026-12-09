module

import Silmaril.Wasm.Wax.Full.Conditions.Defs
import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
meta import Silmaril.Wasm.Wax.Full.Conditions.Defs
meta import Silmaril.Wasm.Wax.Full.FrontEnd.Defs

/-! # The order `collect` visits conditions: nested regression fixtures

Each fixture names its guards `v1`, `v2`, … in source order and pins the order in which
`Conditions.collect` (the `mapModuleM` traversal) visits them. The expected lists were
produced by the `partial` traversal `mapModuleM` replaced (main before #8238), so they pin
that the total traversal keeps its order: a function's body before its attributes,
attributes in order, a conditional's condition before its branches, the then-branch
before the else-branch, statement guards depth first. -/

namespace Silmaril.Wasm.Wax.Full.Conditions.Traversal.Tests

open Silmaril.Wasm.Wax.Full

partial def names : Cond → List String
  | .var v => [v.desc]
  | .and l | .or l => l.flatMap names
  | .not c => names c
  | .cmp _ a b => names a ++ names b
  | _ => []

/-- The guards' variables, in the order `collect` visits them. -/
def order (s : String) : Option (List String) :=
  (frontEndString {} s).toOption.map fun m => (Conditions.collect m).flatMap names

-- func-attr+stmt
#guard order "#[export = \"f\", if(v1)]\n#[start, if(v2)]\nfn f(x: i32) -> i32 {\n  #[if(v3)] { nop; } #[else] { #[if(v4)] { nop; } }\n  if x { nop; } else { #[if(v5)] { nop; } }\n  loop { #[if(v6)] { nop; } }\n  if x { #[if(v7)] { nop; } } else { #[if(v8)] { #[if(v9)] { nop; } } }\n  #[if(v10)] { if x { #[if(v11)] { nop; } } }\n  1;\n}\n" == some ["v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v1", "v2"]
-- fields-nested
#guard order "#[if(v1)] { #[export = \"g\", if(v2)] const g: i32 = 1; #[if(v3)] { fn h() { #[if(v4)] { nop; } } } #[else] { fn h() {} } }\n#[else] { #[if(v5)] { const g: i32 = 2; } #[else] { const g: i32 = 3; } }\n#[export = \"k\", if(v6)]\nfn k() { #[if(v7)] { nop; } }\n" == some ["v1", "v2", "v3", "v4", "v5", "v7", "v6"]
-- tag
#guard order "#[export = \"t\", if(v1)]\ntag t(i32);\n#[if(v2)] { tag u(); }\n" == some ["v1", "v2"]
-- memory+data
#guard order "memory m: i32 [1];\n#[if(v1)] { data d1 @ m[8] = \"ab\"; }\n#[else] { data d1 @ m[0] = \"cd\"; }\n#[export = \"m2\", if(v2)]\nmemory m2: i32 [1];\n" == some ["v1", "v2"]
-- table+elem
#guard order "fn a() {}\ntable t: &?func [4];\n#[if(v1)] { elem e: &?func @ t[0] = [a]; }\n#[export = \"t2\", if(v2)]\ntable t2: &?func [4];\n" == some ["v1", "v2"]
-- imports
#guard order "#[if(v1)] { import \"env\" { fn log(x: i32); } }\n#[if(v2)] { import \"env\" fn h() -> i32; }\nimport \"env\" const base: i32;\n" == some ["v1", "v2"]
-- global-init-attr
#guard order "#[export = \"g\", if(v1)]\nconst g: i32 = 1;\n#[if(v2)] { #[if(v3)] { #[export = \"x\", if(v4)] fn x() { #[if(v5)] { nop; } #[else] { #[if(v6)] { nop; } } } } }\n" == some ["v1", "v2", "v3", "v5", "v6", "v4"]
-- try-match
#guard order "tag e(i32);\nfn f(x: i32) {\n  try { #[if(v1)] { nop; } } catch { e => { _; #[if(v2)] { nop; } } _ => { #[if(v4)] { nop; } } }\n  loop { #[if(v3)] { nop; } }\n}\n" == some ["v1", "v2", "v4", "v3"]

-- `apply` rewrites exactly the visited conditions: none is left open.
#guard match frontEndString {} "#[export = \"f\", if(v1)]\nfn f(x: i32) { #[if(v2)] { nop; } #[else] { #[if(v3)] { nop; } } }\n" with
  | .ok m =>
    let vs : Conditions.Vars := [("v1", { kind := .bool }), ("v2", { kind := .bool }), ("v3", { kind := .bool })]
    let ρ : Conditions.Config := [("v1", .bool true), ("v2", .bool false), ("v3", .bool true)]
    (Conditions.collect (Conditions.apply vs ρ m)).flatMap names == []
  | .error _ => false

-- The one excluded position, a module annotation's attribute guard, cannot be written: the
-- inner-attribute grammar has no guard (upstream `parser.mly` 877–883, `attr_guard = None`),
-- and `wax` v0.3.0 rejects this source the same way.
#guard (frontEndString {} "#![module = \"m\", if(a)]\nfn f() {}\n").toOption.isNone
#guard (frontEndString {} "#![module = \"m\"]\nfn f() {}\n").toOption.isSome

end Silmaril.Wasm.Wax.Full.Conditions.Traversal.Tests

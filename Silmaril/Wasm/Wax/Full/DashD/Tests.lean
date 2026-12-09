module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Full `-D` compilation against the configuration check: regression fixtures

For each source and full `-D` assignment, with `ρ` the kept configuration agreeing with the
assignment and `mc` its specialized module
(`specialize [("<configuration>", .bool true)] (apply vs ρ m)`), these check on the shipped
functions:

* `agree` (WAT, `mode` `.wax` or `.plain`): `compileWat` under `-D` is `toWat` on `mc`
  (the shape `DashD.Thms.compileWat_full` proves), and `mc` has no open condition; and,
  checked on these fixtures only, the lowering `checkConfigurations` stores for `ρ` (in a
  run without `-D`), rendered, is the same text;
* `agreeBinary`: `compile` under `-D` gives the bytes of `toOutput` on `mc` followed by
  binary encoding (the shape `DashD.Thms.compile_full` proves); and, checked on these
  fixtures only, resolving, validating and encoding the stored lowering gives the same
  bytes.

The stored-lowering comparisons are not proved: the check's cache compares modules with
an opaque derived `BEq` (#8290). -/

namespace Silmaril.Wasm.Wax.Full.DashD.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Pipeline Silmaril.Wasm.Wax.Full.Target

/-- The kept configuration agreeing with `env`, its specialized module, and the lowering
the configuration check stores for it. -/
def representative (src : String) (env : List (String × CondValue)) :
    Option (Module Loc × Text.Module) := do
  let m ← (parseString src).toOption
  let conds := openConds m
  let vs ← (conds.foldlM Conditions.scan []).toOption
  let cs ← (Conditions.configurations vs conds).toOption
  let target := conds.map fun c => (evalCond env c).toOption.map (· == CondResult.true_)
  let ρ ← cs.find? (fun ρ => conds.map (some ∘ Conditions.eval vs ρ) == target)
  let mc ← (specialize [("<configuration>", .bool true)] (Conditions.apply vs ρ m)).toOption
  let (_, lowered) ← (checkConfigurations {} m).toOption
  let t ← lowered.lookup ρ
  return (mc, t)

def agreeBinary (src : String) (env : List (String × CondValue)) : Bool := Id.run do
  let some (mc, t) := representative src env | return false
  let o : Options := { defines := env }
  let encode (x : Except Error Output) : Except Error ByteArray :=
    x >>= fun out => (Binary.outputBytes out).mapError Error.encode
  let viaRep := encode (toOutput o mc)
  let stored := encode (do
    let out ← (Resolve.module_ (resolveOptions o) t).mapError Error.resolve
    validate (Lower.customDescriptorsOn mc (moduleOptions o)) out
    return out)
  let same (a b : Except Error ByteArray) : Bool := match a, b with
    | .ok x, .ok y => x.toList == y.toList | _, _ => false
  let dashD := compile o src.toUTF8
  return (openConds mc).isEmpty && same dashD viaRep && same dashD stored

def agree (src : String) (env : List (String × CondValue)) (mode : Wat.Mode := .wax) : Bool := Id.run do
  let some m := (parseString src).toOption | return false
  let conds := openConds m
  let some vs := (conds.foldlM Conditions.scan []).toOption | return false
  let some cs := (Conditions.configurations vs conds).toOption | return false
  let target := conds.map fun c => (evalCond env c).toOption.map (· == CondResult.true_)
  let some ρ := cs.find? (fun ρ => conds.map (some ∘ Conditions.eval vs ρ) == target) | return false
  let some mc := (specialize [("<configuration>", .bool true)] (Conditions.apply vs ρ m)).toOption
    | return false
  let o : Options := { defines := env }
  let dashD := compileWat o mode src.toUTF8
  let viaRep := toWat o mode mc
  let some (_, lowered) := (checkConfigurations {} m).toOption | return false
  let some t := lowered.lookup ρ | return false
  let stored := (Wat.renderModule mode t).mapError Error.encode
  let sameStr (a b : Except Error String) : Bool := match a, b with
    | .ok x, .ok y => x == y | _, _ => false
  return (openConds mc).isEmpty && sameStr dashD viaRep && sameStr dashD stored

#guard agree "#[if(a)] { fn f() -> i32 { 1; } } #[else] { fn f() -> i32 { 2; } }\n#[export = \"f\", if(a)]\nfn g() {}\n"
  [("a", .bool true)]
#guard agree "#[if(a)] { fn f() -> i32 { 1; } } #[else] { fn f() -> i32 { 2; } }\n#[export = \"f\", if(a)]\nfn g() {}\n"
  [("a", .bool false)]
#guard agree ("#[if(a)] { fn x() {} } #[else] { #[if(b)] { fn y() {} } #[else] { fn z() {} } }\n" ++
    "fn f() { #[if(a)] { nop; } #[else] { #[if(b)] { unreachable; } #[else] { nop; nop; } } }\n")
  [("a", .bool false), ("b", .bool false)]
#guard agree "#[if(v >= (1, 2, 0))] { fn h() -> i32 { 1; } } #[else] { fn h() -> i32 { 0; } }\n"
  [("v", .version 1 3 0)]
#guard agree "#[if(t = \"wasi\")] { fn h() {} }\nfn k() { #[if(t != \"web\")] { nop; } }\n"
  [("t", .string "web".toUTF8.toList)]
-- Plain WAT (`--desugar`) on the same kind of fixture.
#guard agree "#[if(a)] { fn f() -> i32 { 1; } } #[else] { fn f() -> i32 { 2; } }\n#[export = \"f\", if(a)]\nfn g() {}\n"
  [("a", .bool false)] .plain

-- Binary output: own bytes against the representative's, and the stored lowering's.
#guard agreeBinary "#[if(a)] { fn f() -> i32 { 1; } } #[else] { fn f() -> i32 { 2; } }\n#[export = \"f\", if(a)]\nfn g() {}\n"
  [("a", .bool true)]
#guard agreeBinary "#[if(v >= (1, 2, 0))] { fn h() -> i32 { 1; } } #[else] { fn h() -> i32 { 0; } }\n"
  [("v", .version 1 3 0)]

end Silmaril.Wasm.Wax.Full.DashD.Tests

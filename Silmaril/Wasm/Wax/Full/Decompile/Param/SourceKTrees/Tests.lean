module

import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees.Thms

/-! # Source text of the `KTree` profile through the production pipeline

The statement tests use arbitrary function lists and also check the original named `hd`
argument. Two mutually recursive `i32` functions instantiate the UTF-8 theorem.
The interpreter checks that the pipeline accepts their text and rejects duplicate exports. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTrees

section

variable (fs : List (String × KFn)) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)

example (p : Module Loc) (hp : SameUpToLoc p (ktreesAst fs)) :
    ∃ o, Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  toOutput_of_same_total hnd hcalls hp

example : ∃ p o, parseBytes (ktreesText fs).toUTF8 = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
    Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  toOutput_parseBytes_ktreesText_total fs hnd hcalls

example : ∃ p o, parseString (ktreesText fs) = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
    Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  toOutput_parseString_ktreesText_total fs hnd hcalls

example : ∃ txt p o, Render.render (ktreesAst fs) = .ok txt ∧ parseBytes txt.toUTF8 = .ok p ∧
    Pipeline.toOutput {} p = .ok o ∧ Resolve.module_ {} (ktreesLowered fs) = .ok o :=
  toOutput_render_ktreesAst_total fs hnd hcalls

variable (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999 ∧ p.2.2.depth + 2 ≤ Lower.dispatchFuel)

example (p : Module Loc) (hp : SameUpToLoc p (ktreesAst fs)) :=
  toOutput_of_same hnd hcalls (hd := hd) hp
example := toOutput_parseBytes_ktreesText fs hnd hcalls (hd := hd)
example := toOutput_parseString_ktreesText fs hnd hcalls (hd := hd)
example := toOutput_render_ktreesAst fs hnd hcalls (hd := hd)

end

/-- `f_0(x_0, x_1) = f_1(x_0, 7)` and `f_1(x_0, x_1) = x_0 + f_0(x_1, x_0)`, both `i32`. -/
abbrev good : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (.lit 7)⟩),
   ("b", ⟨.i32, .bin .add (.param 0) (.call 0 (.param 1) (.param 0))⟩)]

abbrev dup : List (String × KFn) := good.map fun p => ("run", p.2)

example : ∃ p o, parseBytes (ktreesText good).toUTF8 = .ok p ∧ Pipeline.toOutput {} p = .ok o ∧
    Resolve.module_ {} (ktreesLowered good) = .ok o :=
  toOutput_parseBytes_ktreesText_total good (by decide) (by decide)

/-- Whether production parse then `toOutput {}` succeeds on the rendered text. -/
def runs (fs : List (String × KFn)) : Bool :=
  match parseBytes (ktreesText fs).toUTF8 with
  | .ok p => (Pipeline.toOutput {} p).isOk
  | .error _ => false

#guard runs good
#guard !runs dup

end Silmaril.Wasm.Wax.Full.Decompile.Param.SourceKTreesTests

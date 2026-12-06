module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamETrees

@[expose] public section

/-! # The production decompiler on modules of numeric-signature functions with direct calls

`decompile_etreesMod` covers **every** list `fs` of (export name, (signature, body)) entries. Each
function has its own single-result numeric signature over `i32`, `i64`, `f32` and `f64`, and an
`ETree` body made of locals, integer and float constants, integer and float binary operators,
float and integer comparisons, `eqz`, the untyped `select`, float unary operators on any operand
(production hoists a foldable one, and the hoist cascades through enclosing operators), direct
calls with
heterogeneously typed operands, and value-typed `block` and `if` (which never branch to their
labels). The production `Convert.decompile` of `etreesMod fs` returns
`etreesAst fs`. `etreesMod_valid` proves `ModuleValid`.

**The hypotheses** are all explicit conditions on the input data:

* `fs.length < 2 ^ 32`: exact function and type indices;
* distinct export names, which validation requires;
* `paramsBounded fs`: every signature has fewer than `2 ^ 32` parameters, so local indices are
  exact;
* `typesOk fs`, decidable: every body has its function's result type under `ETree.ty?`. A call
  needs an existing callee whose parameters are exactly its operands' types; validation needs
  that. There is no restriction on statement prefixes: every node of the profile composes them.

There is no acyclicity condition. Nothing about the decompiler's output or success is assumed.

**The proof** uses the production function and local tables:

* production `types?` on one rec group per function returns the signatures' definitions
  (`NumSig.Thms`), and function `i` has type `i`;
* production `funcCheck` and `Stack.funcState?` build each body context from that definition;
* in the body context, local `k` is parameter `k` and function `j` has its signature;
* every well-typed body is reified (`Reify.Thms`: `reifies_local`, `reifies_int`, `reifies_float`,
  `reifies_bin`, `reifies_fbin`, `reifies_fcmp`, `reifies_icmp`, `reifies_eqz`, `reifies_select`,
  `reifies_funop`,
  `reifies_call`, `reifies_block`, `reifies_if`). The reification holds in any context with the
  body's locals and the module's function table, so block and `if` bodies are reified in the
  actual inner context `C.withLabel [t]`;
* every well-typed body reifies with its statement prefix (`ReifiesP`, `reifies_etreeIn`). Prefixes
  compose by production's cut (`reifiesP_bin`, `reifiesP_fbin`, `reifiesP_fcmp`, `reifiesP_icmp`,
  `reifiesP_funop`, `reifiesP_eqz`, `reifiesP_select`, `reifiesP_call`, `reifiesP_block`,
  `reifiesP_if`). The function body converts to `ETree.stmts = pw.1 ++ [pw.2]`
  (`forest_reifiedP`). So the module theorem covers production's hoisted output through every node
  of the profile, at any depth. Statement order and holes are exactly as production emits them;
* validation, fold, the type fields and the function fields follow.

`decompile_hetero`, `decompile_recursive`, `decompile_control`, `decompile_floats`, `decompile_fops`,
`decompile_fcmp`, `decompile_select`, `decompile_funop`, `decompile_hoist`, `decompile_nested`,
`decompile_eqzPrefix` and `decompile_nodePrefixes` are concrete instances checked by the kernel.

**Scope:** floats appear as constants, parameters, results, call operands and block results.
Not covered:

* reference-typed or non-defaultable declared locals, and writing locals (`local.set`,
  `local.tee`);
* multi-value results and conversions;
* float text readback;
* branches to labels, parameter blocks and loops;
* render, parse, lowering and bytes.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile, any number of numeric-signature functions with declared locals and direct
calls.** Each function field is its declared locals' declarations (`declsOf`) followed by its
body's statements. -/
theorem decompile_etreesModL (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : localsBoundedL fs) (htys : typesOkL fs = true) :
    Convert.decompile (etreesModL fs) = .ok (etreesAstL fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP.decompile_etrees fs hlen hnd hb htys

/-- The module with declared locals is valid under the same hypotheses. -/
theorem etreesModL_valid (fs : List (String × EFnL)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : localsBoundedL fs) (htys : typesOkL fs = true) :
    Silmaril.Wasm.Validation.ModuleValid (etreesModL fs) :=
  Silmaril.Wasm.Validation.validate?_isSome_iff.mp
    (Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP.validate_etrees fs hlen hnd hb htys)

/-- **The local index partition**: `localTy? ps ls k`, parameter `k` for `k < ps.length` and
declared local `k - ps.length` otherwise, is local `k` of `ps ++ ls`. That is how the typing
(`typesOkL`) and the body context read locals. -/
theorem localTy_eq (ps ls : List Silmaril.Wasm.NumType) (k : Nat) :
    localTy? ps ls k = (ps ++ ls)[k]? :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP.localTy_eq ps ls k

theorem embedL_length (fs : List (String × EFn)) : (embedL fs).length = fs.length := by
  simp [embedL]

theorem embedL_names (fs : List (String × EFn)) : (embedL fs).map Prod.fst = fs.map Prod.fst := by
  simp [embedL, Function.comp_def]

theorem localsBounded_embedL (fs : List (String × EFn)) (hb : paramsBounded fs) :
    localsBoundedL (embedL fs) := by
  intro p hp
  simp only [embedL, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  simpa [EFn.toL] using hb q hq

/-- **Decompile, any number of numeric-signature functions with direct calls** (no declared
locals): the special case of `decompile_etreesModL`. -/
theorem decompile_etreesMod (fs : List (String × EFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : paramsBounded fs) (htys : typesOk fs = true) :
    Convert.decompile (etreesMod fs) = .ok (etreesAst fs) :=
  decompile_etreesModL (embedL fs) (by rw [embedL_length]; exact hlen)
    (by rw [embedL_names]; exact hnd) (localsBounded_embedL fs hb) htys

/-- The module is valid under the same hypotheses. -/
theorem etreesMod_valid (fs : List (String × EFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : paramsBounded fs) (htys : typesOk fs = true) :
    Silmaril.Wasm.Validation.ModuleValid (etreesMod fs) :=
  etreesModL_valid (embedL fs) (by rw [embedL_length]; exact hlen)
    (by rw [embedL_names]; exact hnd) (localsBounded_embedL fs hb) htys

/-- `f_0 : (i32, i64, f64) → i64` returns `x_1`. `f_1 : (i64, f64) → i64` calls
`f_0(5, x_0 + (1 : i64), x_1)`, with operands of three different types. -/
def heteroFns : List (String × EFn) :=
  [("a", (([.int .i32, .int .i64, .float .f64], .int .i64), .local 1)),
   ("b", (([.int .i64, .float .f64], .int .i64),
     .call 0 [.int .i32 5, .bin .i64 .add (.local 0) (.int .i64 1), .local 1]))]

/-- **Kernel-checked witness: a heterogeneous call.** -/
theorem decompile_hetero : Convert.decompile (etreesMod heteroFns) = .ok (etreesAst heteroFns) :=
  decompile_etreesMod heteroFns (by decide) (by decide) (by decide) (by decide)

/-- `f_0 : (f64, i32) → f64` calls itself as `f_0(x_0, x_1 - 1)`. `f_1 : () → i32` calls itself
with no operands, as `f_1() + 7`. -/
def recursiveFns : List (String × EFn) :=
  [("loop", (([.float .f64, .int .i32], .float .f64),
     .call 0 [.local 0, .bin .i32 .sub (.local 1) (.int .i32 1)])),
   ("spin", (([], .int .i32), .bin .i32 .add (.call 1 []) (.int .i32 7)))]

/-- **Kernel-checked witness: recursive calls**, including a zero-argument self-call. -/
theorem decompile_recursive :
    Convert.decompile (etreesMod recursiveFns) = .ok (etreesAst recursiveFns) :=
  decompile_etreesMod recursiveFns (by decide) (by decide) (by decide) (by decide)

/-- `f_0 : (i32, f64) → f64` is `if x_0 => f64 { do f64 { x_1 } } else { f_0(x_0, x_1) }`.
`f_1 : (i32) → i32` is `do i32 { f_1(x_0) } + 1`. `f_2 : (i64) → i64` calls itself on two nested
blocks around an `if` with a constant condition. -/
def controlFns : List (String × EFn) :=
  [("a", (([.int .i32, .float .f64], .float .f64),
     .ite (.float .f64) (.local 0) (.block (.float .f64) (.local 1)) (.call 0 [.local 0, .local 1]))),
   ("b", (([.int .i32], .int .i32),
     .bin .i32 .add (.block (.int .i32) (.call 1 [.local 0])) (.int .i32 1))),
   ("c", (([.int .i64], .int .i64),
     .call 2 [.block (.int .i64)
       (.block (.int .i64) (.ite (.int .i64) (.int .i32 0) (.local 0) (.int .i64 3)))]))]

/-- **Kernel-checked witness: value-typed blocks and `if`**, nested, as operands, and around
recursive calls. -/
theorem decompile_control :
    Convert.decompile (etreesMod controlFns) = .ok (etreesAst controlFns) :=
  decompile_etreesMod controlFns (by decide) (by decide) (by decide) (by decide)

/-- Float constants as operands. `f_0 : (f32) → f32` calls itself on `-1.5 : f32`.
`f_1 : (f64, i32) → f64` chooses between `inf` and a self-call on a negative NaN with payload 1.
`f_2 : () → f32` is a block around the smallest positive subnormal `f32`. -/
def floatFns : List (String × EFn) :=
  [("a", (([.float .f32], .float .f32), .call 0 [.flt .f32 0xBFC00000#32])),
   ("b", (([.float .f64, .int .i32], .float .f64),
     .ite (.float .f64) (.local 1) (.flt .f64 0x7FF0000000000000#64)
       (.call 1 [.flt .f64 0xFFF8000000000001#64, .local 1]))),
   ("c", (([], .float .f32), .block (.float .f32) (.flt .f32 0x00000001#32)))]

/-- **Kernel-checked witness: float constants**, negative, infinite, NaN and subnormal, as call
operands, branches and block results. -/
theorem decompile_floats : Convert.decompile (etreesMod floatFns) = .ok (etreesAst floatFns) :=
  decompile_etreesMod floatFns (by decide) (by decide) (by decide) (by decide)

/-- Float binary operators. `f_0 : (f64, f64) → f64` is `(x_0 + x_1).copysign(x_0 / -2.0)`.
`f_1 : (f32) → f32` is `f_1(x_0.min(1.0 : f32)) * x_0.max(x_0 - x_0)`, with a self-call. -/
def fopsFns : List (String × EFn) :=
  [("a", (([.float .f64, .float .f64], .float .f64),
     .fbin .f64 .copysign (.fbin .f64 .add (.local 0) (.local 1))
       (.fbin .f64 .div (.local 0) (.flt .f64 0xC000000000000000#64)))),
   ("b", (([.float .f32], .float .f32),
     .fbin .f32 .mul (.call 1 [.fbin .f32 .min (.local 0) (.flt .f32 0x3F800000#32)])
       (.fbin .f32 .max (.local 0) (.fbin .f32 .sub (.local 0) (.local 0)))))]

/-- **Kernel-checked witness: float binary operators**, all seven, at both widths, nested, with
constants and a self-call. -/
theorem decompile_fops : Convert.decompile (etreesMod fopsFns) = .ok (etreesAst fopsFns) :=
  decompile_etreesMod fopsFns (by decide) (by decide) (by decide) (by decide)

/-- Float comparisons. `f_0 : (f64, f64) → f64` is `if x_0 < x_1 => f64 { x_0 } else { x_1 }`.
`f_1 : (f32, f32) → i32` is `(x_0 == x_1) + (x_0 != 0.0) + ((x_0 >= x_1) & (x_0 + x_1 <= x_1))`,
mixing comparison results with `i32` arithmetic and a float operand. -/
def fcmpFns : List (String × EFn) :=
  [("min", (([.float .f64, .float .f64], .float .f64),
     .ite (.float .f64) (.fcmp .f64 .lt (.local 0) (.local 1)) (.local 0) (.local 1))),
   ("count", (([.float .f32, .float .f32], .int .i32),
     .bin .i32 .add
       (.bin .i32 .add (.fcmp .f32 .eq (.local 0) (.local 1))
         (.fcmp .f32 .ne (.local 0) (.flt .f32 0#32)))
       (.bin .i32 .and (.fcmp .f32 .ge (.local 0) (.local 1))
         (.fcmp .f32 .le (.fbin .f32 .add (.local 0) (.local 1)) (.local 1)))))]

/-- **Kernel-checked witness: float comparisons** as an `if` condition and as `i32` operands. -/
theorem decompile_fcmp : Convert.decompile (etreesMod fcmpFns) = .ok (etreesAst fcmpFns) :=
  decompile_etreesMod fcmpFns (by decide) (by decide) (by decide) (by decide)

/-- Integer comparisons, `eqz` and `select`. `f_0 : (i64, i64, i32) → i64` is
`x_0 <u x_1 ? x_0 : x_1`. `f_1 : (i32, f64, f64) → f64` is `!x_0 ? x_1 : f_1(x_0 - 1, x_2, x_1)`.
`f_2 : (i32, i32) → i32` is `(x_0 >=s x_1) + !(x_0 == 0)`. -/
def selectFns : List (String × EFn) :=
  [("minu", (([.int .i64, .int .i64, .int .i32], .int .i64),
     .sel (.local 0) (.local 1) (.icmp .i64 (.lt .unsigned) (.local 0) (.local 1)))),
   ("pick", (([.int .i32, .float .f64, .float .f64], .float .f64),
     .sel (.local 1) (.call 1 [.bin .i32 .sub (.local 0) (.int .i32 1), .local 2, .local 1])
       (.eqz .i32 (.local 0)))),
   ("cmp", (([.int .i32, .int .i32], .int .i32),
     .bin .i32 .add (.icmp .i32 (.ge .signed) (.local 0) (.local 1))
       (.eqz .i32 (.icmp .i32 .eq (.local 0) (.int .i32 0)))))]

/-- **Kernel-checked witness: integer comparisons, `eqz` and `select`**, at `i32`, `i64` and
`f64`, with a recursive call as a `select` operand. -/
theorem decompile_select : Convert.decompile (etreesMod selectFns) = .ok (etreesAst selectFns) :=
  decompile_etreesMod selectFns (by decide) (by decide) (by decide) (by decide)

/-- Float unary operators on non-foldable operands. `f_0 : (f64, f64) → f64` is
`(x_0 + x_1).sqrt().abs()`. `f_1 : (f32) → f32` is `-f_1(x_0.floor()) * x_0.nearest()`, where the
negation applies to the call. -/
def funopFns : List (String × EFn) :=
  [("a", (([.float .f64, .float .f64], .float .f64),
     .funop .f64 .abs (.funop .f64 .sqrt (.fbin .f64 .add (.local 0) (.local 1))))),
   ("b", (([.float .f32], .float .f32),
     .fbin .f32 .mul (.funop .f32 .neg (.call 1 [.funop .f32 .floor (.local 0)]))
       (.funop .f32 .nearest (.local 0))))]

/-- **Kernel-checked witness: float unary operators**, nested, on locals, operators and calls. -/
theorem decompile_funop : Convert.decompile (etreesMod funopFns) = .ok (etreesAst funopFns) :=
  decompile_etreesMod funopFns (by decide) (by decide) (by decide) (by decide)

/-- Hoisted bodies. `f_0 : () → f32` is `sqrt` of the literal `4.0 : f32`, which decompiles to
the statements `(4.0 : f32); _.sqrt();`. `f_1 : (f64) → f64` is `sqrt` of `-x_0`, which decompiles
to `-x_0; _.sqrt();`. `f_2 : (f64) → f64` calls `f_1` inline, so hoisted and inline bodies mix
in one module. -/
def hoistFns : List (String × EFn) :=
  [("a", (([], .float .f32), .hoist .f32 .sqrt (.flt .f32 0x40800000#32))),
   ("b", (([.float .f64], .float .f64), .hoist .f64 .sqrt (.funop .f64 .neg (.local 0)))),
   ("c", (([.float .f64], .float .f64), .call 1 [.fbin .f64 .add (.local 0) (.local 0)]))]

/-- **Kernel-checked witness: production's hoisted output, at module level.** -/
theorem decompile_hoist : Convert.decompile (etreesMod hoistFns) = .ok (etreesAst hoistFns) :=
  decompile_etreesMod hoistFns (by decide) (by decide) (by decide) (by decide)

/-- The witness's first body is exactly the two hoisted statements. -/
theorem hoistFns_stmts :
    ETree.stmts (.hoist .f32 .sqrt (.flt .f32 0x40800000#32)) =
      [floatWax .f32 0x40800000#32, funopWax .sqrt Convert.hole] := rfl

/-- Nested hoisting. `f_0` is `x_0 + sqrt(4.0)`, whose body is `[x_0, 4.0, _ + _.sqrt()]`.
`f_1` is `sqrt(4.0) * abs(4.0)`, whose body is `[4.0, _.sqrt(), 4.0, _ * _.abs()]`. `f_2` hoists
inside a comparison inside `i32` arithmetic. `f_3` is a chain of unary operators. -/
def nestedFns : List (String × EFn) :=
  [("right", (([.float .f32], .float .f32),
     .fbin .f32 .add (.local 0) (.funop .f32 .sqrt (.flt .f32 0x40800000#32)))),
   ("both", (([.float .f32], .float .f32),
     .fbin .f32 .mul (.funop .f32 .sqrt (.flt .f32 0x40800000#32))
       (.funop .f32 .abs (.flt .f32 0x40800000#32)))),
   ("deep", (([.float .f32, .float .f32], .int .i32),
     .bin .i32 .add
       (.fcmp .f32 .lt (.local 0) (.funop .f32 .neg (.funop .f32 .sqrt (.flt .f32 0x40800000#32))))
       (.icmp .i32 .eq (.int .i32 1) (.int .i32 2)))),
   ("chain", (([.float .f32], .float .f32),
     .funop .f32 .sqrt (.funop .f32 .neg (.funop .f32 .floor (.local 0)))))]

/-- **Kernel-checked witness: nested hoisting at module level**, with production's cascade. -/
theorem decompile_nested :
    Convert.decompile (etreesMod nestedFns) = .ok (etreesAst nestedFns) :=
  decompile_etreesMod nestedFns (by decide) (by decide) (by decide) (by decide)

/-- The first body's statements, spelled out: `x_0` becomes a statement, then the hoisted
literal, then `_ + _.sqrt()`. -/
theorem nestedFns_right_stmts :
    (ETree.fbin .f32 .add (.local 0) (.funop .f32 .sqrt (.flt .f32 0x40800000#32))).stmts =
      [Convert.mk (.get (Convert.ident (Convert.localName 0))), floatWax .f32 0x40800000#32,
       fbinWax .add Convert.hole (funopWax .sqrt Convert.hole)] := by
  rfl

/-- A prefix through `eqz`: `f_0 : (f32) → i32` is `eqz (x_0 < sqrt(4.0))`. Its body is
`[x_0, 4.0, !(_ < _.sqrt())]`: the comparison's cascade, then `eqz` on the remaining expression. -/
def eqzPrefixFns : List (String × EFn) :=
  [("a", (([.float .f32], .int .i32),
     .eqz .i32 (.fcmp .f32 .lt (.local 0) (.funop .f32 .sqrt (.flt .f32 0x40800000#32)))))]

/-- **Kernel-checked witness: a statement prefix through `eqz`.** -/
theorem decompile_eqzPrefix :
    Convert.decompile (etreesMod eqzPrefixFns) = .ok (etreesAst eqzPrefixFns) :=
  decompile_etreesMod eqzPrefixFns (by decide) (by decide) (by decide) (by decide)

/-- Its body, spelled out. -/
theorem eqzPrefixFns_stmts :
    (ETree.eqz .i32 (.fcmp .f32 .lt (.local 0)
      (.funop .f32 .sqrt (.flt .f32 0x40800000#32)))).stmts =
      [Convert.mk (.get (Convert.ident (Convert.localName 0))), floatWax .f32 0x40800000#32,
       eqzWax (fcmpWax .lt Convert.hole (funopWax .sqrt Convert.hole))] := by
  rfl

/-- Prefixes through calls, `select`, blocks and `if`, the shapes probed against production:
* a call with a hoist in each argument position: `f_0(sqrt(4.0), x_1)`, and the cascade
  `f_1(x_0, sqrt(4.0))`;
* a `select` with a hoisting first operand;
* a block with a prefixed body, under `+`;
* an `if` with a prefixed condition and a prefixed branch;
* a `select` whose condition hoists, so both arms become statements. -/
def nodePrefixFns : List (String × EFn) :=
  let sq : ETree := .funop .f32 .sqrt (.flt .f32 0x40800000#32)
  let s2 : NumSig := ([.float .f32, .float .f32], .float .f32)
  [("c1", (s2, .call 0 [sq, .local 1])),
   ("c2", (s2, .call 1 [.local 0, sq])),
   ("s", (s2, .sel sq (.local 1) (.int .i32 1))),
   ("b", (s2, .fbin .f32 .add (.block (.float .f32) sq) (.local 0))),
   ("i", (s2, .ite (.float .f32) (.fcmp .f32 .lt (.local 0) sq) sq (.local 1))),
   ("sc", (s2, .sel (.local 0) (.local 1) (.fcmp .f32 .lt (.local 0) sq)))]

/-- **Kernel-checked witness: statement prefixes through calls, `select`, blocks and `if`.** -/
theorem decompile_nodePrefixes :
    Convert.decompile (etreesMod nodePrefixFns) = .ok (etreesAst nodePrefixFns) :=
  decompile_etreesMod nodePrefixFns (by decide) (by decide) (by decide) (by decide)

/-- Declared locals. `f_0 : (i32, f64) → f64` declares `[i64, f64]` and returns `x_3 + x_1`, reading
the second declared local (index `2 + 1`) and a parameter. `f_1 : () → i32` declares `[i32]` and
returns `x_0 + 1`. `f_2 : (f32) → f32` declares `[f32, f32]` and returns `x_2 * sqrt(4.0)`, so a
hoisted literal follows the declarations. -/
def localsFns : List (String × EFnL) :=
  [("a", ⟨([.int .i32, .float .f64], .float .f64), [.int .i64, .float .f64],
     .fbin .f64 .add (.local 3) (.local 1)⟩),
   ("b", ⟨([], .int .i32), [.int .i32], .bin .i32 .add (.local 0) (.int .i32 1)⟩),
   ("c", ⟨([.float .f32], .float .f32), [.float .f32, .float .f32],
     .fbin .f32 .mul (.local 2) (.funop .f32 .sqrt (.flt .f32 0x40800000#32))⟩)]

/-- **Kernel-checked witness: declared locals**, with the index partition and the declarations
before the body. -/
theorem decompile_locals : Convert.decompile (etreesModL localsFns) = .ok (etreesAstL localsFns) :=
  decompile_etreesModL localsFns (by decide) (by decide) (by decide) (by decide)

/-- The first function's field body, spelled out: `let x_2: i64; let x_3: f64; x_3 + x_1;`. -/
theorem localsFns_a_body :
    declsOf 2 [.int .i64, .float .f64] ++ (ETree.fbin .f64 .add (.local 3) (.local 1)).stmts =
      [Convert.mk (.let_ [(some (Convert.ident (Convert.localName 2)), some .i64)] none),
       Convert.mk (.let_ [(some (Convert.ident (Convert.localName 3)), some .f64)] none),
       fbinWax .add (Convert.mk (.get (Convert.ident (Convert.localName 3))))
         (Convert.mk (.get (Convert.ident (Convert.localName 1))))] := by
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param

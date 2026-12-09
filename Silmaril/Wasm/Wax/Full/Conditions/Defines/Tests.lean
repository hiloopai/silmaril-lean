module

import Silmaril.Wasm.Wax.Full.Conditions.Defs
import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
meta import Silmaril.Wasm.Wax.Full.Conditions.Defs
meta import Silmaril.Wasm.Wax.Full.FrontEnd.Defs

/-! # Partial `-D`: specialization in two steps against one

For a source and bindings `e₁`, `e₂`, on the shipped `specialize`:
* `seq`: `specialize e₂` applied to `specialize e₁ m`;
* `comp`: `specialize (e₁ ++ e₂) m`, one `-D` with both;
* `law`: both succeed with equal modules (derived `BEq` and `repr`, which prints every
  location), and specializing twice under `e₁` gives the module once does.

Positive fixtures have disjoint bindings of the right kinds (the hypotheses of
`Conditions.Thms.evalCond_compose`, whose module-level counterpart is checked here, not
proved). The two negative fixtures are witnesses against dropping a hypothesis, each pinned by
which side does what: an overlap (both succeed, with different modules: the combined
`-D` takes the later binding, the first pass has already decided), and a binding of the
wrong kind under a short-circuit (the staged first pass fails with the kind diagnostic,
the combined pass succeeds). The same two are given directly on `evalCond`. -/

namespace Silmaril.Wasm.Wax.Full.Conditions.Defines.Tests

open Silmaril.Wasm.Wax.Full

/-- Both steps succeed and give the same module, by derived equality and by `repr`
(which prints every location). -/
def okSame (a b : Except String (Module Loc)) : Bool := match a, b with
  | .ok x, .ok y => x == y && reprStr x == reprStr y
  | _, _ => false

/-- Parse, with a parse failure as an error (so no fixture can pass on a parse regression). -/
def parse (src : String) : Except String (Module Loc) :=
  (parseString src).mapError fun e => s!"parse error: {e.message}"

def seq (src : String) (e₁ e₂ : List (String × CondValue)) : Except String (Module Loc) :=
  parse src >>= specialize e₁ >>= specialize e₂

def comp (src : String) (e₁ e₂ : List (String × CondValue)) : Except String (Module Loc) :=
  parse src >>= specialize (e₁ ++ e₂)

/-- The two-step law, with both sides successful, and idempotence of the first step. A
parse failure makes it false. -/
def law (src : String) (e₁ e₂ : List (String × CondValue)) : Bool :=
  match parse src with
  | .error _ => false
  | .ok m =>
    okSame (seq src e₁ e₂) (comp src e₁ e₂) &&
      okSame (specialize e₁ m >>= specialize e₁) (specialize e₁ m)

/-- A condition's shape, in source syntax (variables by name). -/
partial def shape : Cond → String
  | .var v => v.desc
  | .and l => "all(" ++ ", ".intercalate (l.map shape) ++ ")"
  | .or l => "any(" ++ ", ".intercalate (l.map shape) ++ ")"
  | .not c => "not(" ++ shape c ++ ")"
  | .cmp _ a b => shape a ++ " ? " ++ shape b
  | .string _ => "\"…\""
  | .version .. => "(…)"

/-- The open conditions of a successful result, by shape. -/
def openShapes (r : Except String (Module Loc)) : Option (List String) :=
  r.toOption.map fun m => (Conditions.collect m).map shape

def B (b : Bool) : CondValue := .bool b

def src1 : String :=
  "#[if(all(a, b, c))] { fn f() {} }\n" ++
  "fn g() { #[if(any(a, all(b, c)))] { nop; } #[else] { unreachable; } }\n" ++
  "#[export = \"x\", if(not(all(a, b)))]\nfn h() {}\n"

def src2 : String :=
  "#[if(v >= (1, 0, 0))] { fn f() {} } #[else] { #[if(t = \"w\")] { fn f() {} } }\n"

def src3 : String :=
  "#[if(a)] { #[if(b)] { fn f() {} } #[else] { fn g() {} } }\nfn k() { #[if(not(a))] { #[if(b)] { nop; } } }\n"

-- Positive: disjoint, well-kinded bindings; both sides succeed with equal modules.
#guard law src1 [("a", B true)] [("b", B true)]
#guard law src1 [("c", B true)] [("a", B false)]
#guard law src1 [("zz", B true)] [("b", B false)]
#guard law src2 [("t", .string "w".toUTF8.toList)] [("v", .version 0 9 0)]
#guard law src3 [("b", B false)] [("a", B true)]
#guard law src3 [("a", B false)] [("b", B true)]
-- An empty first or second `-D` (`specialize []` is the identity).
#guard law src2 [] [("v", .version 2 0 0)]
#guard law src2 [("v", .version 2 0 0)] []

-- A source that does not parse makes `law` false (no vacuous pass).
#guard !law "#[if(all(a, b" [("a", B true)] [("b", B true)]

-- The residual guard shrinks: `all(a, b, c)` → `all(b, c)` → `c`.
def src4 : String := "#[if(all(a, b, c))] { fn f() {} }\n"
#guard openShapes (parse src4) == some ["all(a, b, c)"]
#guard openShapes (parse src4 >>= specialize [("a", B true)]) == some ["all(b, c)"]
#guard openShapes (seq src4 [("a", B true)] [("b", B true)]) == some ["c"]
#guard openShapes (comp src4 [("a", B true)] [("b", B true)]) == some ["c"]

-- Negative, overlap (`a` bound in both): both sides succeed, with different modules.
#guard match seq src1 [("a", B true)] [("a", B false)], comp src1 [("a", B true)] [("a", B false)] with
  | .ok x, .ok y => !(x == y)
  | _, _ => false
-- Negative, a binding of the wrong kind under a short-circuit: the staged first pass
-- fails with the kind diagnostic, the combined pass succeeds.
def src5 : String := "#[if(any(a, t = \"x\"))] { fn f() {} }\n"
#guard match seq src5 [("t", B true)] [("a", B true)], comp src5 [("t", B true)] [("a", B true)] with
  | .error msg, .ok _ => (msg.splitOn "is not set to a string").length == 2 &&
      (msg.splitOn "parse error").length == 1
  | _, _ => false

/-! ## The proved domain: field-level guards only (`specialize_compose_fields`) -/

def src6 : String :=
  "#[if(a)] { #[if(b)] { fn f() {} } #[else] { fn g() {} } }\n" ++
  "#[else] { #[if(v >= (1, 0, 0))] { fn h() {} } }\nfn k() {}\n"

-- A branch selected in the second step, inside one left open by the first.
#guard law src6 [("b", B false)] [("a", B true)]
-- The else branch selected in the second step, its inner guard decided in the first.
#guard law src6 [("v", .version 2 0 0)] [("a", B false)]
-- Still residual after both steps (exact locations kept).
#guard law src6 [("b", B true)] [("zz", B false)]
#guard openShapes (seq src6 [("b", B true)] [("zz", B false)]) == some ["a", "v ? (…)"]

/-! ## The proved domain with statement guards (`specialize_compose_stmts_ok`) -/

def src7 : String :=
  "fn f() { #[if(a)] { #[if(b)] { nop; } #[else] { unreachable; } nop; } #[else] { #[if(t = \"w\")] { nop; } } }\n" ++
  "const g: i32 = do { #[if(b)] { nop; } 1; };\n"

-- Statements spliced in the second step, inside a body the first left open.
#guard law src7 [("b", B false)] [("a", B true)]
-- The else body selected in the second step, its guard decided in the first.
#guard law src7 [("t", .string "w".toUTF8.toList)] [("a", B false)]
-- Still residual after both steps (locations kept).
#guard law src7 [("b", B true)] [("zz", B false)]
#guard openShapes (seq src7 [("b", B true)] [("zz", B false)]) == some ["a", "t ? \"…\""]

/-! ## Guarded attributes (`specialize_compose_attrs_ok`) -/

def src8 : String :=
  "#[export = \"f\", if(all(a, b))]\n#[start, if(any(a, c))]\nfn f() { #[if(b)] { nop; } }\n" ++
  "#[export = \"g\", if(not(b))]\nconst g: i32 = 1;\n" ++
  "import \"env\" { #[export = \"q\", if(c)] fn q(); }\n"

/-- The guards of a successful result's attributes, by shape, in field order. -/
def guardShapes (r : Except String (Module Loc)) : Option (List (String × Option String)) :=
  r.toOption.map fun m => m.flatMap fun f =>
    let attrs : List Attribute := match f.desc with
      | .func _ _ _ _ a | .global _ _ _ _ a => a
      | .import_ _ d => d.desc.attributes
      | .importGroup _ ds => ds.flatMap (·.desc.attributes)
      | _ => []
    attrs.map fun a => (a.name, a.guard.map (shape ·.desc))

-- Kept with a residual guard, kept with its guard dropped, and dropped:
-- `b := true` leaves `all(a, b)` as `a`, decides `any(a, c)` not at all, drops `not(b)`.
#guard guardShapes (parse src8 >>= specialize [("b", B true)]) ==
  some [("export", some "a"), ("start", some "any(a, c)"), ("export", some "c")]
-- `a := true` next: both remaining function guards are true (kept, guard dropped).
#guard guardShapes (seq src8 [("b", B true)] [("a", B true)]) ==
  some [("export", none), ("start", none), ("export", some "c")]
#guard law src8 [("b", B true)] [("a", B true)]
#guard law src8 [("a", B false)] [("b", B false), ("c", B true)]
#guard law src8 [("c", B false)] [("zz", B true)]

-- Outside the walk: a data segment's guarded attribute is returned as it is by both passes.
def src9 : String := "memory m: i32 [1];\n#[export = \"x\", if(a)]\ndata d @ m[0] = \"ab\";\n"
#guard law src9 [("a", B true)] [("b", B true)]
#guard openShapes (seq src9 [("a", B true)] [("b", B true)]) == some ["a"]

-- Negative, a binding of the wrong kind under a short-circuit in an attribute guard: the
-- staged first pass fails with the kind diagnostic, the combined pass succeeds.
def src10 : String := "#[export = \"f\", if(any(a, t = \"x\"))]\nfn f() {}\n"
#guard match seq src10 [("t", B true)] [("a", B true)], comp src10 [("t", B true)] [("a", B true)] with
  | .error msg, .ok _ => (msg.splitOn "is not set to a string").length == 2 &&
      (msg.splitOn "parse error").length == 1
  | _, _ => false

/-! ## Idempotence (`specialize_idem_fields`) -/

/-- Specializing twice under `e` gives the module once does, both successful. -/
def idem (src : String) (e : List (String × CondValue)) : Bool :=
  okSame (parse src >>= specialize e >>= specialize e) (parse src >>= specialize e)

-- In the proved domain: field-level guards, residual after the first pass.
#guard idem src6 [("b", B true)]
#guard openShapes (parse src6 >>= specialize [("b", B true)] >>= specialize [("b", B true)]) ==
  some ["a", "v ? (…)"]
-- The residual `all(b, c)` is re-evaluated to itself.
#guard idem src4 [("a", B true)]
#guard idem src2 [("t", .string "w".toUTF8.toList)]
-- A decided outer conditional exposing an undecided inner guard: `a := true` splices the
-- outer branch, whose `#[if(b)]` stays open; the second pass leaves it as it is.
def src11 : String := "#[if(a)] { #[if(b)] { fn f() {} } #[else] { fn g() {} } }\nfn k() {}\n"
#guard idem src11 [("a", B true)]
#guard openShapes (parse src11 >>= specialize [("a", B true)]) == some ["b"]
#guard openShapes (parse src11 >>= specialize [("a", B true)] >>= specialize [("a", B true)]) == some ["b"]
-- An empty `-D`: `specialize []` returns the module as it is.
#guard okSame (parse src11 >>= specialize []) (parse src11)
#guard openShapes (parse src11 >>= specialize []) == some ["a", "b"]
-- With statement guards (`specialize_idem_stmts`): `a := true` decides the field guard,
-- splicing in a function whose body's `#[if(b)]` stays open; the second pass leaves it.
def src12 : String :=
  "#[if(a)] { fn f() { #[if(b)] { nop; } #[else] { unreachable; } } }\n#[else] { fn f() {} }\n" ++
  "const g: i32 = do { #[if(b)] { nop; } 1; };\n"
#guard idem src12 [("a", B true)]
#guard openShapes (parse src12 >>= specialize [("a", B true)]) == some ["b", "b"]
#guard openShapes (parse src12 >>= specialize [("a", B true)] >>= specialize [("a", B true)]) ==
  some ["b", "b"]
#guard idem src7 [("b", B true)]
-- With guarded attributes (`specialize_idem_attrs`): `p := true` decides the field guard,
-- exposing two guarded attributes; under `b := true` (the same `e`), `all(b, c)` is kept as
-- the residual `c`, and the attribute guarded by `not(b)` is dropped. The second pass leaves
-- the result as it is.
def src13 : String :=
  "#[if(p)] {\n#[export = \"f\", if(all(b, c))]\n#[start, if(not(b))]\nfn f() {}\n}\n" ++
  "#[else] { fn f() {} }\n"
#guard idem src13 [("p", B true), ("b", B true)]
#guard guardShapes (parse src13 >>= specialize [("p", B true), ("b", B true)]) ==
  some [("export", some "c")]
#guard guardShapes (parse src13 >>= specialize [("p", B true), ("b", B true)] >>=
    specialize [("p", B true), ("b", B true)]) == some [("export", some "c")]
#guard idem src8 [("b", B true)]
-- Outside the premises, observed (not proved): a binding of the wrong kind that a
-- short-circuit skips, with a residual elsewhere; and a residual that is not well-formed.
#guard idem "#[if(any(a, t = \"x\"))] { fn f() {} }\n#[if(c)] { fn h() {} }\n" [("a", B true), ("t", B true)]
#guard idem "#[if(t < \"x\")] { fn f() {} }\n" [("zz", B true)]
-- A binding of the wrong kind under a residual: the first pass itself fails.
#guard match parse src5 >>= specialize [("t", B true)] with
  | .error msg => (msg.splitOn "is not set to a string").length == 2
  | .ok _ => false

/-! ## The evaluator itself: one witness per dropped hypothesis of `evalCond_compose` -/

def L (s : String) : Located String := ⟨s, ⟨0, 0⟩⟩

-- Overlap: `a` alone. `e₁` decides it true; the combined `-D` takes `e₂`'s false.
#guard (match evalCond [("a", B true)] (.var (L "a")) with | .ok .true_ => true | _ => false)
#guard (match evalCond ([("a", B true)] ++ [("a", B false)]) (.var (L "a")) with | .ok .false_ => true | _ => false)
-- Wrong kind: `any(a, t = "x")` with `t` a boolean. `e₁ = {t}` alone reports a
-- diagnostic; `e₁ ++ e₂` with `a` true short-circuits before evaluating `t`.
def anyAT : Cond := .or [.var (L "a"), .cmp .eq (.var (L "t")) (.string ⟨"x".toUTF8.toList, ⟨0, 0⟩⟩)]
#guard match evalCond [("t", B true)] anyAT with | .error _ => true | .ok _ => false
#guard (match evalCond ([("t", B true)] ++ [("a", B true)]) anyAT with | .ok .true_ => true | _ => false)

end Silmaril.Wasm.Wax.Full.Conditions.Defines.Tests

module

public import Silmaril.Wasm.Wax.Full.Quote.Elab
meta import Silmaril.Wasm.Wax.Full.Quote.Elab
meta import Lean.Elab.GuardMsgs

/-! # Tests for the `wax_module%` quotation

Three things are pinned here:

1. **A successful quotation**, against an explicitly written `Silmaril.Wasm.Module`. The
   source is the `add` example of `Silmaril.Wasm.Wax.Full.Pipeline.Tests`, whose binary that
   module compares byte for byte with `wax` v0.3.0; this pins the module the Core 3.0 decoder
   reads from those same bytes.
2. **Raw and multi-line string literals**, by quoting the same program again as an indented
   `r#"…"#` literal and as a plain `r"…"` literal, and pinning that the results are equal.
3. **Failures.** The mapping `Pipeline.Error → Failure` is pinned **constructor by
   constructor**, separately from the wording of any one stage message, because
   `Pipeline.classify` decides between a typing verdict and an unimplemented construct by
   reading message text. Then three kinds are exercised on real input: a rejection by this
   Lean pipeline, a lane that does not lower a construct yet, and a Core 3.0 decoder rejection
   on emitted bytes. `Failure.invalidOutput` is reachable only from a lowering defect, so it is
   pinned on the constructor alone.

No file is read and no executable is run: every source here is a Lean string literal.
-/

namespace Silmaril.Wasm.Wax.Full.Quote.Tests

open Silmaril.Wasm

/-! ## A successful quotation, pinned

`#[export = "add"] fn add(x: i32, y: i32) -> i32 { x + y; }`, written with escapes. -/

public def add : Silmaril.Wasm.Module :=
  wax_module% "#[export = \"add\"]\nfn add(x: i32, y: i32) -> i32 { x + y; }\n"

/-- The module the quotation produces, written out. One recursive group holding
`[i32, i32] → [i32]`; one function of that type with no locals, whose body reads both
parameters and adds them; one export of it. -/
example : add =
    { types :=
        [{ types :=
             [{ final_ := true, supertypes := [],
                body := .func { params := [.num (.int .i32), .num (.int .i32)],
                                results := [.num (.int .i32)] } }] }],
      funcs :=
        [{ type := { value := 0 }, locals := [],
           body := [.localGet { value := 0 }, .localGet { value := 1 },
                    .intBinOp .i32 .add] }],
      exports := [{ name := "add", index := .func { value := 0 } }] } := rfl

/-! The quoted term is a closed tree of constructors, and depends on no axiom beyond
`propext` — well inside the repository's policy (`policy.toml`). -/

/-- info: 'Silmaril.Wasm.Wax.Full.Quote.Tests.add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms add

/-! ## Raw and multi-line literals

Wax source is normally several lines, and contains `"` in attributes. A raw literal takes it
verbatim, with no escaping, and leading indentation is immaterial to Wax. -/

public def addRaw : Silmaril.Wasm.Module :=
  wax_module%
    r#"#[export = "add"]
       fn add(x: i32, y: i32) -> i32 { x + y; }
    "#

example : addRaw = add := rfl

/-- A plain `r"…"` literal, on a program with no `"` of its own, written over three lines. -/
public def square : Silmaril.Wasm.Module :=
  wax_module%
    r"fn square(x: i32) -> i32 {
        x * x;
      }
     "

/-- The same program written with escapes gives the same module: the literal's spelling is
not part of the quotation's meaning. -/
example : square = wax_module% "fn square(x: i32) -> i32 { x * x; }\n" := rfl

meta section

/-! ## Classifying a pipeline error, constructor by constructor

Three constructors keep their own meaning and must not be folded together, whatever the
message says:

* `Pipeline.Error.unsupported` is a lane that does not lower a construct yet;
* `Pipeline.Error.invalid` is the pipeline's **own target validator** rejecting the output its
  lowering generated — a defect in this development, documented there as a lowering bug. It is
  not a verdict on the program and must not become `Failure.rejected`;
* everything else is this pipeline rejecting the input, carrying the pipeline's own message. -/

#guard Failure.ofPipeline (.unsupported "gc" "no cont types yet") ==
  .unsupported "gc" "no cont types yet"
#guard Failure.ofPipeline (.invalid "function 0: type mismatch") ==
  .invalidOutput "function 0: type mismatch"
#guard Failure.ofPipeline (.typing "type mismatch") == .rejected "type mismatch"
#guard Failure.ofPipeline (.specialize "bad -D value") == .rejected "bad -D value"
#guard Failure.ofPipeline (.resolve "cannot be emitted") == .rejected "cannot be emitted"
#guard Failure.ofPipeline (.encode "too large") == .rejected "too large"

/-! `invalid` is not a rejection of the input, and its message is not wrapped in the
pipeline's `"invalid output: …"` rendering, which `Error.message` would have produced had it
been folded into `rejected`. -/

#guard (Failure.ofPipeline (.invalid "function 0: type mismatch")).isInputRejection == false
#guard (Failure.ofPipeline (.typing "type mismatch")).isInputRejection

#guard (Failure.rejected "m").isInputRejection
#guard (Failure.unsupported "gc" "m").isInputRejection == false
#guard (Failure.invalidOutput "m").isInputRejection == false
#guard (Failure.coreDecode "m").isInputRejection == false

#guard (Failure.rejected "m").message == "the Lean Wax pipeline rejected this module: m"
#guard (Failure.unsupported "gc" "m").message ==
  "not lowered yet by this development's gc lane (the program may be valid Wax): m"
#guard (Failure.invalidOutput "m").message ==
  "this development's lowering produced output its own validator rejected: m"
#guard (Failure.coreDecode "m").message ==
  "Core 3.0 decoder rejection on the emitted binary: m"

/-! ## Failures on real input

### A rejection by this Lean pipeline

What the reference compiler does with these inputs is not claimed here. -/

#guard match quoted "fn f(x: i32) -> i32 { x +; }\n" with
  | .error (.rejected m) => m == "25-26: Expecting an expression."
  | _ => false

/-! The elaborator reports it at the literal, naming which pipeline rejected it. -/

/-- error: wax_module%: the Lean Wax pipeline rejected this module: 25-26: Expecting an expression. -/
#guard_msgs in
#check wax_module% "fn f(x: i32) -> i32 { x +; }\n"

-- An unbound name reaches the same kind, through a typing verdict rather than a parse error.
#guard match quoted "#[export = \"f\"]\nfn f() -> i32 { g(); }\n" with
  | .error (.rejected m) => m == "32-33: unbound variable `g`"
  | _ => false

/-! ### A Core 3.0 decoder rejection

A `shared` memory is the WebAssembly threads proposal. The pipeline compiles the module and
emits bytes; this repository's Core 3.0 reader then refuses them, so there is no module term —
and that is not a complaint about the program. This particular reader message happens to name
the profile boundary. The constructor promises no such thing: on the corpus most of its
messages say only `"bad composite type"` or `"heap type index out of range"`, and a malformed
encoding or a reader limit would land in it too. -/

#guard match quoted "memory mem: i32 [1, 4] shared;\n" with
  | .error (.coreDecode m) =>
    m == "decoder: limits flags 0x3 outside the profile (at byte 12)"
  | _ => false

/-- info: false -/
#guard_msgs in
#eval match quoted "memory mem: i32 [1, 4] shared;\n" with
  | .error f => f.isInputRejection
  | .ok _ => true

-- `#guard_msgs` compares the message as one line, so this docstring is not wrapped.
/-- error: wax_module%: Core 3.0 decoder rejection on the emitted binary: decoder: limits flags 0x3 outside the profile (at byte 12) -/
#guard_msgs in
#check wax_module% "memory mem: i32 [1, 4] shared;\n"

/-! ### A lane that does not lower a construct yet

Two `#[if(…)]` configurations that each type-check on their own, but whose combined output the
module lane does not decide. The program may be good Wax; only the owning lane is reported,
and that owner is read off the stage's message, so the wording is not pinned. -/

def openConditional : String :=
  "#[if(p)]\n{ const g: i64 = 1; }\n#[else]\n{ const g: i32 = 1; }\n" ++
  "#[export = \"f\"]\nfn f() { let x = g + 1; }\n"

#guard match quoted openConditional with
  | .error (.unsupported owner _) => owner == "module"
  | _ => false

#guard match quoted openConditional with
  | .error f => f.isInputRejection == false
  | .ok _ => false

/-! ### Options

The quotation uses the pinned upstream defaults. `quoted` takes the option record, so the same
program can be checked under a `-D` binding that resolves the conditional above: it then has
one configuration and lowers. -/

#guard (quoted openConditional { defines := [("p", .bool false)] }).toOption.isSome
#guard (quoted openConditional { defines := [("p", .bool true)] }).toOption.isSome

end

end Silmaril.Wasm.Wax.Full.Quote.Tests

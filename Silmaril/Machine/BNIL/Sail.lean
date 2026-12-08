module

public import Silmaril.Machine.BNIL.SailIR

@[expose] public section

namespace Silmaril.Machine.BNIL.Sail

def hex (word : UInt64) : String :=
  let digits := Nat.toDigits 16 word.toNat
  "0x" ++ String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

def localName (slot : Nat) : String := s!"v{slot}"

def localInit (slot : Nat) : String := s!"init{slot}"

def assignLocal (dst : Nat) (value : String) : String :=
  s!"{localName dst} = {value}; {localInit dst} = true;"

def maskWith (width : Nat) (text : String) : String :=
  if width == 64 then text else s!"(({text}) & {hex (mask width (~~~0))})"

def sextLow (width : Nat) (text : String) : String :=
  if width == 64 then text
  else s!"sail_sign_extend(truncate(({text}), {width}), 64)"

/-- Sign extension fills the bits above the declared width when its sign bit
    is set. Preserve the original payload, as in the executable primitive. -/
def sext (width : Nat) (text : String) : String :=
  if width == 64 then text
  else s!"(let sext_arg = {text} in ({sextLow width "sext_arg"} | sext_arg))"

open SailIR (SailExpr SailStmt SailTerm SailPhi SailBlock SailFn SailProgram)

def compileExpr : Expr → SailExpr
  | .literal width word => .literal (mask width word)
  | .var width slot => .mask width (.readLocal slot)
  | .unary .not arg => .mask arg.width (.notVec (compileExpr arg))
  | .cast kind width arg =>
    .mask width (if kind == .sext then .sext arg.width (compileExpr arg) else compileExpr arg)
  | .select cond yes no => .ite (compileExpr cond) (compileExpr yes) (compileExpr no)
  | .binary op lhs rhs =>
    let a := compileExpr lhs
    let b := compileExpr rhs
    let width := lhs.width
    match op with
    | .add => .mask width (.word .add a b)
    | .sub => .mask width (.word .sub a b)
    | .and => .word .and a b
    | .or => .word .or a b
    | .xor => .word .xor a b
    | .shl => .letShift .shl width a b
    | .lshr => .letShift .lshr width a b
    | .ashr => .letShift .ashr width a b
    | .eq => .compare .eq width a b
    | .ne => .compare .ne width a b
    | .ult => .compare .ult width a b
    | .ule => .compare .ule width a b
    | .ugt => .compare .ugt width a b
    | .uge => .compare .uge width a b
    | .slt => .compare .slt width a b
    | .sle => .compare .sle width a b
    | .sgt => .compare .sgt width a b
    | .sge => .compare .sge width a b

def compileStmt : Stmt → SailStmt
  | .assign dst value => .assignLocal dst (compileExpr value)
  | .load dst width endian addr => .memLoad dst width endian (compileExpr addr)
  | .store width endian addr value =>
    .memStore width endian (compileExpr addr) (.mask (8 * width) (compileExpr value))
  | .call dst id args => .call dst id (args.map compileExpr)

def compileTerm : Term → SailTerm
  | .br dst => .goto dst
  | .condBr cond yes no => .condGoto (compileExpr cond) yes no
  | .ret value => .ret (compileExpr value)
  | .tailCall id args => .tailCall id (args.map compileExpr)
  | .trap => .trap

def compilePhi (phi : Phi) : SailPhi :=
  ⟨phi.dst, phi.incoming.map (fun (pred, slot) => ((pred : Int), slot))⟩

def compileBlock (block : Block) : SailBlock :=
  ⟨block.label, block.phis.map compilePhi, block.body.map compileStmt, compileTerm block.term⟩

def compileFn (f : Function) : SailFn := ⟨f.params, f.locals, f.blocks.map compileBlock⟩

def compile (p : Program) : SailProgram := ⟨p.functions.map compileFn⟩

def expr : SailExpr → String
  | .literal value => hex value
  | .readLocal slot => s!"read_local({localName slot}, {localInit slot})"
  | .notVec arg => s!"not_vec({expr arg})"
  | .mask width arg => maskWith width (expr arg)
  | .sext width arg => sext width (expr arg)
  | .ite cond yes no => s!"(if {expr cond} != {hex 0} then {expr yes} else {expr no})"
  | .word op lhs rhs =>
    let a := expr lhs
    let b := expr rhs
    match op with
    | .add => s!"({a} + {b})"
    | .sub => s!"sub_bits({a}, {b})"
    | .and => s!"({a} & {b})"
    | .or => s!"({a} | {b})"
    | .xor => s!"xor_vec({a}, {b})"
  | .compare op width lhs rhs =>
    let a := expr lhs
    let b := expr rhs
    let boolResult (cond : String) := s!"(if {cond} then {hex 1} else {hex 0})"
    let comparison (fn : String) (signed : Bool) :=
      let render (arg : String) := if signed then s!"signed({sext width arg})" else s!"unsigned({arg})"
      boolResult s!"{render a} {fn} {render b}"
    match op with
    | .eq => boolResult s!"{a} == {b}"
    | .ne => boolResult s!"{a} != {b}"
    | .ult => comparison "<" false
    | .ule => comparison "<=" false
    | .ugt => comparison ">" false
    | .uge => comparison ">=" false
    | .slt => comparison "<" true
    | .sle => comparison "<=" true
    | .sgt => comparison ">" true
    | .sge => comparison ">=" true
  | .letShift op width arg count =>
    let (fn, word, fill) := match op with
      | .shl => ("sail_shiftleft", "shift_arg", hex 0)
      | .lshr => ("sail_shiftright", "shift_arg", hex 0)
      | .ashr =>
        let word := sext width "shift_arg"
        ("sail_arith_shiftright", word,
          s!"(if signed({sextLow width "shift_arg"}) < 0 then {hex (mask width (~~~0))} else {hex 0})")
    let inner := s!"{fn}({word}, shift_count)"
    let inner := match op with | .lshr => inner | _ => maskWith width inner
    s!"(let shift_arg = {expr arg} in let shift_count = unsigned({expr count}) in " ++
      s!"if shift_count >= {width} then {fill} else {inner})"

def call (id : Nat) (args : List String) (internal : Bool := true) : String :=
  (if internal then s!"bnil_impl_{id}(" else s!"bnil_{id}(") ++ String.intercalate ", " args ++ ")"

def endianCode : Endian → String
  | .little => "true"
  | .big => "false"

def statement : SailStmt → String
  | .assignLocal dst value => assignLocal dst (expr value)
  | .memLoad dst width endian addr =>
    assignLocal dst s!"mem_load({expr addr}, {width}, {endianCode endian})"
  | .memStore width endian addr value =>
    "{ " ++ s!"let addr = {expr addr}; let i = memory_index(addr, {width}); " ++
      s!"mem_store_at(i, addr, {width}, {endianCode endian}, {expr value}); " ++ "};"
  | .call dst id args => assignLocal dst (call id (args.map expr))

def terminator : SailTerm → String
  | .goto dst => s!"pc = {dst}"
  | .condGoto cond yes no => s!"pc = (if {expr cond} != {hex 0} then {yes} else {no})"
  | .ret value => s!"ret_value = {expr value}; pc = -1"
  | .tailCall id args => s!"ret_value = {call id (args.map expr)}; pc = -1"
  | .trap => "assert(false, \"BNIL trap\"); pc = -1"

def phiExpression (phi : SailPhi) (render : Nat → String) (fallback : String) : String :=
  let arms := phi.incoming.map fun (pred, src) => s!"{pred} => {render src}"
  "match prev { " ++ String.intercalate ", " (arms ++ ["_ => { assert(false, \"bad phi edge\"); " ++
    fallback ++ " }"]) ++ " }"

def block (b : SailBlock) (renderTerm : SailTerm → String := terminator) : String :=
  -- Like Lean's phi, an edge moves the optional value. An undefined incoming
  -- slot stays undefined until an expression actually reads it.
  let read := b.phis.flatMap fun phi =>
    [s!"let phi{phi.dst} : bits(64) = {phiExpression phi localName (hex 0)};",
     s!"let phi_init{phi.dst} : bool = {phiExpression phi localInit "false"};"]
  let save := b.phis.map fun phi =>
    s!"{localName phi.dst} = phi{phi.dst}; {localInit phi.dst} = phi_init{phi.dst};"
  let lines := read ++ save ++ b.body.map (fun stmt => "tick(); " ++ statement stmt) ++
    ["tick();", s!"prev = {b.label};", renderTerm b.term]
  s!"    {b.label} => " ++ "{\n      " ++ String.intercalate "\n      " lines ++ "\n    }"

def signature (id : Nat) (f : SailFn) (internal : Bool) : String :=
  let args := if f.params.isEmpty then "unit" else
    String.intercalate ", " (f.params.map fun _ => "bits(64)")
  let name := if internal then s!"bnil_impl_{id}" else s!"bnil_{id}"
  s!"val {name} : ({args}) -> bits(64)\n"

/-- Reuse the dispatch loop for a tail call to the current function. Capture
    arguments in parameter order before replacing any slots. As in `entry`,
    non-parameters start undefined. Memory, tag and remaining fuel survive. -/
def restart (f : SailFn) (args : List SailExpr) : String :=
  let capture := (f.params.zip args).map fun (i, arg) =>
    s!"let next_arg{i} : bits(64) = {expr arg};"
  let reset := (List.range f.locals).map fun i =>
    if f.params.contains i then assignLocal i s!"next_arg{i}"
    else s!"{localName i} = {hex 0}; {localInit i} = false;"
  String.intercalate "\n      " (capture ++ reset ++ ["prev = -1;", s!"pc = {f.blocks[0]!.label}"])

def function (id : Nat) (f : SailFn) : String :=
  let params := f.params.map fun loc => s!"arg{loc}"
  let args := String.intercalate ", " params
  let selfArgs (t : SailTerm) := match t with
    | .tailCall target argv => if target == id then some argv else none
    | _ => none
  let loops := f.blocks.any fun b => (selfArgs b.term).isSome
  let renderTerm (t : SailTerm) := match selfArgs t with
    | some argv => restart f argv
    | none => terminator t
  let returns := f.blocks.any fun b => match b.term with
    | .ret _ => true
    | .tailCall target _ => target != id
    | _ => false
  let retDecl := if returns then "var" else "let"
  let vars := (List.range f.locals).flatMap fun i =>
    let parameter := f.params.contains i
    let initial := if parameter then s!"arg{i}" else hex 0
    let assigned := f.blocks.any fun block =>
      block.phis.any (·.dst == i) || block.body.any fun
        | .assignLocal slot _ | .memLoad slot _ _ _ | .call slot _ _ => slot == i
        | .memStore _ _ _ _ => false
    let decl := if loops || assigned then "var" else "let"
    [s!"  {decl} {localName i} : bits(64) = {initial};",
     s!"  {decl} {localInit i} : bool = {if parameter then "true" else "false"};"]
  s!"function bnil_impl_{id}({args}) = " ++ "{\n" ++ String.intercalate "\n" vars ++ "\n" ++
    s!"  var pc : int = {f.blocks[0]!.label};\n" ++
    s!"  var prev : int = -1;\n  {retDecl} ret_value : bits(64) = 0x0000000000000000;\n" ++
    "  while pc != -1 do {\n    match pc {\n" ++
    String.intercalate ",\n" ((f.blocks.toList.map fun b => block b renderTerm) ++
      ["    _ => { assert(false, \"unknown BNIL block\"); pc = -1 }"]) ++
    "\n    };\n  };\n  ret_value\n}\n"

def runtime (layout : MemoryLayout) : String := Id.run do
  let mut base := 0
  let mut checks := ""
  for r in layout.regions do
    let start := r.base.toNat
    checks := checks ++ s!"  if a >= {start} & a + width <= {start + r.size} then a - {start} + {base} else\n"
    base := base + r.size
  let code := r#"
default Order dec
$include <prelude.sail>

val emit_trace = impure "print_endline" : string -> unit
register memory : vector(TOTAL_SIZE, bits(8))
register byte_init : vector(TOTAL_SIZE, bool)
register tag : int
register fuel : int

val tick : unit -> unit
function tick() = {
  assert(fuel > 0, "BNIL instruction budget exhausted");
  fuel = fuel - 1
}

val read_local : (bits(64), bool) -> bits(64)
function read_local(value, initialized) = {
  assert(initialized, "BNIL read of undefined local");
  value
}

val memory_index : (bits(64), int) -> int
function memory_index(addr, width) = {
  assert(width > 0 & width <= 8, "BNIL invalid access width");
  let a = unsigned(addr);
REGION_CHECKS
  { assert(false, "BNIL address outside its memory region"); 0 }
}

val read_init : int -> bool
function read_init(i) = if i >= 0 & i < TOTAL_SIZE then byte_init[i] else false

val read_byte : int -> bits(8)
function read_byte(i) =
  if i >= 0 & i < TOTAL_SIZE then {
    assert(read_init(i), "BNIL read of uninitialized byte");
    memory[i]
  }
  else { assert(false, "invalid byte index"); 0x00 }

val set_byte : (int, bits(8), bool) -> unit
function set_byte(i, v, initialized) =
  if i >= 0 & i < TOTAL_SIZE then { memory[i] = v; byte_init[i] = initialized }
  else assert(false, "invalid byte index")

val csv_field : (string, string) -> string
function csv_field(s, value) = concat_str(s, concat_str(",", value))

val event : (int, bits(64), int, bits(64)) -> unit
function event(op, addr, width, value) = {
  let s = csv_field("event", dec_str(tag));
  let s = csv_field(s, dec_str(op));
  let s = csv_field(s, bits_str(addr));
  let s = csv_field(s, dec_str(width));
  emit_trace(csv_field(s, bits_str(value)))
}

val raw_load : (int, int, bool) -> bits(64)
function raw_load(i, width, little) = {
  var out : bits(64) = 0x0000000000000000;
  foreach (offset from 0 to (width - 1)) {
    let shift = (if little then offset else width - 1 - offset) * 8;
    let b : bits(64) = sail_zero_extend(read_byte(i + offset), 64);
    out = out | sail_shiftleft(b, shift);
  };
  out
}

val mem_load : (bits(64), int, bool) -> bits(64)
function mem_load(addr, width, little) = {
  let i = memory_index(addr, width);
  let value = raw_load(i, width, little);
  event(0, addr, width, value);
  value
}

val mem_store_at : (int, bits(64), int, bool, bits(64)) -> unit
function mem_store_at(i, addr, width, little, value) = {
  foreach (offset from 0 to (width - 1)) {
    let shift = (if little then offset else width - 1 - offset) * 8;
    set_byte(i + offset, truncate(sail_shiftright(value, shift), 8), true);
  };
  event(1, addr, width, value)
}
"#
  let reset := if layout.totalSize == 0 then "()" else
    s!"foreach (i from 0 to {layout.totalSize - 1}) " ++ "{ set_byte(i, 0x00, false) }"
  let code := code ++ "\nval reset_memory : unit -> unit\nfunction reset_memory() = " ++ reset ++ "\n"
  return code.replace "TOTAL_SIZE" (toString layout.totalSize) |>.replace "REGION_CHECKS" checks

def renderEntry (id : Nat) (f : SailFn) (fuel : Nat := 100000) : String :=
  let args := f.params.map fun loc => s!"arg{loc}"
  signature id f false ++ s!"function bnil_{id}({String.intercalate ", " args}) = " ++
    "{ fuel = " ++ toString fuel ++ "; " ++ call id args ++ " }\n"

def renderProgram (p : SailProgram) (layout : MemoryLayout) (fuel : Nat := 100000) : String :=
  let functions := p.functions.toList.zipIdx
  runtime layout ++ String.join (functions.map fun (f, i) => signature i f true) ++
    String.join (functions.map fun (f, i) => function i f) ++
    String.join (functions.map fun (f, i) => renderEntry i f fuel)

def render (p : SailProgram) (layout : MemoryLayout) (fuel : Nat := 100000) : String :=
  renderProgram p layout fuel

/-- Emit the runtime and every function of a validated program for a valid layout.
    A custom entry point must reset memory, set the event tag and call the
    public wrappers, which reset the budget once per invocation. -/
def emitProgram (p : Program) (layout : MemoryLayout) (fuel : Nat := 100000) : String :=
  renderProgram (compile p) layout fuel

def trial (calls : List Invocation) (index : Nat) : String :=
  let name := s!"trial_{index}"
  let decl := if calls.isEmpty then "let" else "var"
  let steps := calls.flatMap fun invocation =>
    [s!"  tag = {invocation.tag};",
     s!"  row = csv_field(row, dec_str(unsigned({call invocation.target (invocation.args.map hex) false})));"]
  s!"val {name} : unit -> unit\nfunction {name}() = " ++ "{\n  reset_memory();\n" ++
    s!"  {decl} row : string = \"trial,{index}\";\n" ++
    String.join (steps.map (· ++ "\n")) ++
    s!"  emit_trace(row);\n  snapshot({index})\n" ++ "}\n"

def harness (layout : MemoryLayout) (trials : List (List Invocation)) : String :=
  let snapshot := r#"
val snapshot : int -> unit
function snapshot(index) = {
  ROW_DECL row : string = csv_field("mem", dec_str(index));
  SNAPSHOT_LOOP
  emit_trace(row)
}
"#
  let bytes := layout.totalSize
  let loop := if bytes == 0 then "" else
    s!"foreach (i from 0 to {bytes - 1}) " ++ "{\n" ++
    "    row = csv_field(row, if read_init(i) then bits_str(read_byte(i)) else \"-\");\n  };"
  let decl := if bytes == 0 then "let" else "var"
  (snapshot.replace "ROW_DECL" decl).replace "SNAPSHOT_LOOP" loop ++
    String.join (trials.zipIdx.map fun (calls, i) => trial calls i) ++
    "\nval main : unit -> unit\nfunction main() = {\n" ++
    String.join (trials.zipIdx.map fun (_, i) => s!"  trial_{i}();\n") ++ "  ()\n}\n"

/-- Render the program and trials, assuming validated inputs and well-typed
    harness calls. Use `emitChecked` for the Sail 0.20 C replay path. -/
def emit (p : Program) (layout : MemoryLayout) (trials : List (List Invocation))
    (fuel : Nat := 100000) : String :=
  emitProgram p layout fuel ++ harness layout trials

/-- The source validator checks internal calls. Every *external* call must also
    name a declared function with the right arity, even after a trapping call. -/
def acceptsCall (p : Program) (c : Invocation) : Bool :=
  (p.functions[c.target]?.map fun f => f.params.length) == some c.args.length

/-- Check the inputs before rendering for Sail 0.20's C backend. Its generated
    vector initialization loops and indices use signed 32-bit `int`. This bound
    applies to the flat allocation, never to individual 64-bit addresses. -/
def emitChecked (p : Program) (layout : MemoryLayout) (trials : List (List Invocation))
    (fuel : Nat := 100000) : Except String String := do
  p.validate
  unless layout.valid do throw "invalid memory layout"
  unless layout.totalSize < 2^31 do throw "memory exceeds Sail C vector limit"
  unless trials.all (·.all (acceptsCall p)) do throw "unknown target or wrong argument count"
  return emit p layout trials fuel

end Silmaril.Machine.BNIL.Sail

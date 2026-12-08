module

public import Silmaril.Machine.BNIL.Defs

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

def sext (width : Nat) (text : String) : String :=
  if width == 64 then text
  else s!"sail_sign_extend(truncate(({text}), {width}), 64)"

def expr : Expr → String
  | .literal width value => hex (mask width value)
  | .var width slot => maskWith width s!"read_local({localName slot}, {localInit slot})"
  | .unary .not arg => maskWith arg.width s!"not_vec({expr arg})"
  | .cast op width arg => maskWith width (if op == .sext then sext arg.width (expr arg) else expr arg)
  | .select cond yes no => s!"(if {expr cond} != {hex 0} then {expr yes} else {expr no})"
  | .binary op lhs rhs =>
    let a := expr lhs
    let b := expr rhs
    let width := lhs.width
    let boolResult (cond : String) := s!"(if {cond} then {hex 1} else {hex 0})"
    let comparison (fn : String) (signed : Bool) :=
      let render (arg : String) := if signed then s!"signed({sext width arg})" else s!"unsigned({arg})"
      boolResult s!"{render a} {fn} {render b}"
    match op with
    | .add => maskWith width s!"({a} + {b})"
    | .sub => maskWith width s!"sub_bits({a}, {b})"
    | .and => s!"({a} & {b})"
    | .or => s!"({a} | {b})"
    | .xor => s!"xor_vec({a}, {b})"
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
    | .shl | .lshr | .ashr =>
      let fn := if op == .shl then "sail_shiftleft" else if op == .lshr then
        "sail_shiftright" else "sail_arith_shiftright"
      let word := if op == .ashr then sext width "shift_arg" else "shift_arg"
      let zero := if op == .ashr then
        s!"(if signed({word}) < 0 then {hex (mask width (~~~0))} else {hex 0})" else hex 0
      s!"(let shift_arg = {a} in let shift_count = unsigned({b}) in " ++
        s!"if shift_count >= {width} then {zero} else " ++
        maskWith width s!"{fn}({word}, shift_count)" ++ ")"

def call (id : Nat) (args : List String) : String :=
  s!"bnil_{id}(" ++ String.intercalate ", " args ++ ")"

def endianCode : Endian → String
  | .little => "true"
  | .big => "false"

def statement : Stmt → String
  | .assign dst value => assignLocal dst (expr value)
  | .load dst width endian addr =>
    assignLocal dst s!"mem_load({expr addr}, {width}, {endianCode endian})"
  | .store width endian addr value =>
    s!"mem_store({expr addr}, {width}, {endianCode endian}, {maskWith (width * 8) (expr value)});"
  | .call dst id args => assignLocal dst (call id (args.map expr))

def terminator : Term → String
  | .br dst => s!"pc = {dst}"
  | .condBr cond yes no => s!"pc = (if {expr cond} != {hex 0} then {yes} else {no})"
  | .ret value => s!"ret_value = {expr value}; pc = -1"
  | .tailCall id args => s!"ret_value = {call id (args.map expr)}; pc = -1"
  | .trap => "assert(false, \"BNIL trap\"); pc = -1"

def phiExpression (phi : Phi) (render : Nat → String) (fallback : String) : String :=
  let arms := phi.incoming.map fun (pred, src) => s!"{pred} => {render src}"
  "match prev { " ++ String.intercalate ", " (arms ++ ["_ => { assert(false, \"bad phi edge\"); " ++
    fallback ++ " }"]) ++ " }"

def block (b : Block) : String :=
  -- Like Lean's phi, an edge moves the optional value. An undefined incoming
  -- slot stays undefined until an expression actually reads it.
  let read := b.phis.flatMap fun phi =>
    [s!"let phi{phi.dst} : bits(64) = {phiExpression phi localName (hex 0)};",
     s!"let phi_init{phi.dst} : bool = {phiExpression phi localInit "false"};"]
  let save := b.phis.map fun phi =>
    s!"{localName phi.dst} = phi{phi.dst}; {localInit phi.dst} = phi_init{phi.dst};"
  let lines := read ++ save ++ b.body.map statement ++ [s!"prev = {b.label};", terminator b.term]
  s!"    {b.label} => " ++ "{\n      " ++ String.intercalate "\n      " lines ++ "\n    }"

def signature (id : Nat) (f : Function) : String :=
  let args := if f.params.isEmpty then "unit" else
    String.intercalate ", " (f.params.map fun _ => "bits(64)")
  s!"val bnil_{id} : ({args}) -> bits(64)\n"

def function (id : Nat) (f : Function) : String :=
  let params := f.params.map fun loc => s!"arg{loc}"
  let args := String.intercalate ", " params
  let vars := (List.range f.locals).flatMap fun i =>
    let parameter := f.params.contains i
    let initial := if parameter then s!"arg{i}" else hex 0
    let assigned := f.blocks.any fun block =>
      block.phis.any (·.dst == i) || block.body.any fun
        | .assign slot _ | .load slot _ _ _ | .call slot _ _ => slot == i
        | .store _ _ _ _ => false
    let decl := if assigned then "var" else "let"
    [s!"  {decl} {localName i} : bits(64) = {initial};",
     s!"  {decl} {localInit i} : bool = {if parameter then "true" else "false"};"]
  s!"function bnil_{id}({args}) = " ++ "{\n" ++ String.intercalate "\n" vars ++ "\n" ++
    s!"  var pc : int = {f.blocks[0]!.label};\n" ++
    "  var prev : int = -1;\n  var ret_value : bits(64) = 0x0000000000000000;\n" ++
    "  var fuel : int = 100000;\n  while pc != -1 do {\n" ++
    "    assert(fuel > 0, \"BNIL instruction budget exhausted\");\n    fuel = fuel - 1;\n    match pc {\n" ++
    String.intercalate ",\n" ((f.blocks.toList.map block) ++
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

val mem_store : (bits(64), int, bool, bits(64)) -> unit
function mem_store(addr, width, little, value) = {
  let i = memory_index(addr, width);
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

/-- Emit the runtime and every function of a validated program for a valid layout.
    A caller may append its own entry point. -/
def emitProgram (p : Program) (layout : MemoryLayout) : String :=
  runtime layout ++ String.join (p.functions.toList.zipIdx.map fun (f, i) => signature i f) ++
    String.join (p.functions.toList.zipIdx.map fun (f, i) => function i f)

def trial (calls : List Invocation) (index : Nat) : String :=
  let name := s!"trial_{index}"
  let steps := calls.flatMap fun invocation =>
    [s!"  tag = {invocation.tag};",
     s!"  row = csv_field(row, dec_str(unsigned({call invocation.target (invocation.args.map hex)})));"]
  s!"val {name} : unit -> unit\nfunction {name}() = " ++ "{\n  reset_memory();\n" ++
    s!"  var row : string = \"trial,{index}\";\n" ++
    String.join (steps.map (· ++ "\n")) ++
    s!"  emit_trace(row);\n  snapshot({index})\n" ++ "}\n"

def harness (layout : MemoryLayout) (trials : List (List Invocation)) : String :=
  let snapshot := r#"
val snapshot : int -> unit
function snapshot(index) = {
  var row : string = csv_field("mem", dec_str(index));
  SNAPSHOT_LOOP
  emit_trace(row)
}
"#
  let bytes := layout.totalSize
  let loop := if bytes == 0 then "" else
    s!"foreach (i from 0 to {bytes - 1}) " ++ "{\n" ++
    "    row = csv_field(row, if read_init(i) then bits_str(read_byte(i)) else \"-\");\n  };"
  snapshot.replace "SNAPSHOT_LOOP" loop ++
    String.join (trials.zipIdx.map fun (calls, i) => trial calls i) ++
    "\nval main : unit -> unit\nfunction main() = {\n" ++
    String.join (trials.zipIdx.map fun (_, i) => s!"  trial_{i}();\n") ++ "  ()\n}\n"

/-- Execute each trial with fresh memory and emit its event stream, return
    values, and byte snapshot. Bytes are ordered by region, then address. -/
def emit (p : Program) (layout : MemoryLayout) (trials : List (List Invocation)) : String :=
  emitProgram p layout ++ harness layout trials

end Silmaril.Machine.BNIL.Sail

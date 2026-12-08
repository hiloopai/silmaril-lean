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
      let word := if op == .ashr then sext width a else a
      let zero := if op == .ashr then
        s!"(if signed({word}) < 0 then {hex (mask width (~~~0))} else {hex 0})" else hex 0
      s!"(if unsigned({b}) >= {width} then {zero} else " ++
        maskWith width s!"{fn}({word}, unsigned({b}))" ++ ")"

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
    "  var fuel : int = 4096;\n  while pc != -1 do {\n" ++
    "    assert(fuel > 0, \"BNIL instruction budget exhausted\");\n    fuel = fuel - 1;\n    match pc {\n" ++
    String.intercalate ",\n" ((f.blocks.toList.map block) ++
      ["    _ => { assert(false, \"unknown BNIL block\"); pc = -1 }"]) ++
    "\n    };\n  };\n  ret_value\n}\n"

def runtime (layout : MemoryLayout) : String := Id.run do
  let regions := layout.regions
  let total := regions.foldl (fun s r => s + r.size) 0
  let mut base := 0
  let mut checks := ""
  for r in regions do
    let start := r.base.toNat
    checks := checks ++ s!"  if a >= {start} & a + width <= {start + r.size} then a - {start} + {base} else\n"
    base := base + r.size
  let code := r#"
default Order dec
$include <prelude.sail>

val emit_trace = impure "print_endline" : string -> unit
register memory : vector(TOTAL_SIZE, bits(8))
register byte_init : vector(TOTAL_SIZE, bool)
register phase : int
register count_write : int
register min_write : int
register max_write : int

val read_local : (bits(64), bool) -> bits(64)
function read_local(value, initialized) = {
  assert(initialized, "BNIL read of undefined local");
  value
}

val memory_index : (bits(64), int) -> int
function memory_index(addr, width) = {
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
  let s = csv_field("event", dec_str(phase));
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
  if phase == 0 & i < BUFFER_SIZE then {
    if count_write == 0 | i < min_write then min_write = i;
    if i + width - 1 > max_write then max_write = i + width - 1;
    count_write = count_write + width;
  };
  event(1, addr, width, value)
}
"#
  let code := code.replace "TOTAL_SIZE" (toString total) |>.replace "BUFFER_SIZE" (toString layout.buffer.size)
  return code.replace "REGION_CHECKS" checks

def harness (layout : MemoryLayout) (abi : VarintABI) (cases : List (UInt64 × Bool)) : String :=
  let userCases := cases.map fun (word, direct) => s!"  trial({hex word}, {if direct then "true" else "false"});"
  let args := [hex layout.buffer.base, "word", hex abi.frame]
  let getArgs := [hex layout.buffer.base, hex layout.result.base, hex abi.frame]
  let code := r#"
val trial : (bits(64), bool) -> unit
function trial(word, direct) = {
  foreach (i from 0 to LAST_BYTE) { set_byte(i, 0x00, false) };
  count_write = 0;
  min_write = 0;
  max_write = 0;
  let flag : int = if direct then 1 else 0;
  emit_trace(concat_str("case,", concat_str(bits_str(word), concat_str(",", dec_str(flag)))));
  phase = 0;
  let put = if direct then CALL_HELPER else CALL_PUT;
  phase = 1;
  let got = CALL_GET;
  phase = 2;
  let len = CALL_LEN;
  let decoded = raw_load(RESULT_INDEX, 8, true);
  let s = csv_field("result", dec_str(unsigned(put)));
  let s = csv_field(s, dec_str(unsigned(got)));
  let s = csv_field(s, bits_str(decoded));
  let s = csv_field(s, dec_str(unsigned(len)));
  let s = csv_field(s, dec_str(count_write));
  let s = csv_field(s, dec_str(min_write));
  emit_trace(csv_field(s, dec_str(max_write)));
  assert(unsigned(put) <= BUFFER_SIZE, "invalid encoded length");
  foreach (i from 0 to (unsigned(put) - 1)) {
    emit_trace(concat_str("byte,", bits_str(read_byte(i))));
  };
  emit_trace("end")
}

val main : unit -> unit
function main() = {
CASES
  ()
}
"#
  code.replace "LAST_BYTE" (toString (layout.buffer.size + layout.result.size + layout.scratch.size - 1))
    |>.replace "BUFFER_SIZE" (toString layout.buffer.size)
    |>.replace "RESULT_INDEX" (toString layout.buffer.size)
    |>.replace "CALL_HELPER" (call abi.helper args)
    |>.replace "CALL_PUT" (call abi.put args)
    |>.replace "CALL_GET" (call abi.get getArgs)
    |>.replace "CALL_LEN" (call abi.length ["word", hex abi.frame])
    |>.replace "CASES" (String.intercalate "\n" userCases)

def emit (p : Program) (layout : MemoryLayout) (abi : VarintABI)
    (cases : List (UInt64 × Bool)) : String :=
  runtime layout ++ String.join (p.functions.toList.zipIdx.map fun (f, i) => signature i f) ++
    String.join (p.functions.toList.zipIdx.map fun (f, i) => function i f) ++ harness layout abi cases

end Silmaril.Machine.BNIL.Sail

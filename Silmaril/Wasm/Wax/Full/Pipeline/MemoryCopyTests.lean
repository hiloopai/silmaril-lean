module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Named memory copies and the order of stack holes -/

namespace Silmaril.Wasm.Wax.Full.Pipeline.MemoryCopyTests

meta section

-- The source name emits no code. The addition stays after the nop, and both
-- memory indices survive even when every stack operand is implicit.
private def named := "memory dst: i64 [1]; memory src: i32 [1]; fn f(p: i64) { " ++
  "p; nop; dst.copy(src, _ + (1 : i64), 2, 3); unreachable; dst.copy(dst, _, _, _); }"

private def wat := "(memory $dst i64 1)\n(memory $src 1)\n(func $f (param $p i64)\n" ++
  "  local.get $p\n  nop\n  i64.const 1\n  i64.add\n  i32.const 2\n  i32.const 3\n" ++
  "  memory.copy $dst $src\n  unreachable\n  memory.copy $dst $dst\n)\n"

#guard (compile {} named.toUTF8).isOk
#guard (compileWat {} .wax named.toUTF8).toOption == some wat
#guard (compileWat {} .plain named.toUTF8).toOption == some wat

private def typingError {α} (expected : String) : Except Error α → Bool
  | .error (.typing msg) => msg == expected
  | _ => false

/-- Mark the exact span the hole-order diagnostic should identify in all three outputs. -/
private def rejectsAt (before marked after : String) : Bool :=
  let start := "memory dst: i32 [1]; memory src: i32 [1]; " ++ before
  let src := (start ++ marked ++ after).toUTF8
  let pos := start.utf8ByteSize
  let msg := s!"{pos}-{pos + marked.utf8ByteSize}: This expression occurs before a hole `_`."
  typingError msg (compile {} src) &&
    typingError msg (compileWat {} .wax src) && typingError msg (compileWat {} .plain src)

-- Real emissions before a nested hole, within an operand, and in the three-argument form.
#guard rejectsAt "fn f(x: i32) { 3; dst.copy(src, " "x" ", _ + 2, 7); }"
#guard rejectsAt "fn f() { 3; dst.copy(src, " "1" " + _, 2, 7); }"
#guard rejectsAt "fn g() -> i32 { 1; } fn f() { 3; dst.copy(src, " "g" "(), _, 7); }"
#guard rejectsAt "fn f(x: i32) { 3; dst.copy(" "x" ", _, 7); }"

-- A local shadowing either memory prevents the special treatment of the first argument.
#guard rejectsAt "fn f(src: i32) { 3; dst.copy(" "src" ", _, 2, 7); }"
#guard rejectsAt "fn f(dst: i32) { 3; dst.copy(" "src" ", _, 2, 7); }"

end

end Silmaril.Wasm.Wax.Full.Pipeline.MemoryCopyTests

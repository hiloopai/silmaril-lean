module

public import Silmaril.Wasm.Execution.ForthSource.Thms
meta import Silmaril.Wasm.Execution.ForthSource.Defs
meta import Silmaril.Wasm.Execution.ForthVM.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Legacy
import all Init.Data.String.Search
import all Init.Data.String.Slice.Numeric
import all Init.Data.String.Slice.Pattern

/-!
# Compiling and running Forth text

The private Init imports let `cbv` reduce the concrete reader's string
splitting and integer recognition in the kernel.
-/

namespace Silmaril.Wasm.Execution.ForthSource.Examples

open Silmaril.Calculi.Forth

public theorem square_compiles : compile ": sq dup * ; sq" = .ok ⟨[.dup, .mul], 5⟩ := by cbv

public theorem square_code : (compile ": sq dup * ; sq").map Program.code = .ok 0x61 := by
  rw [square_compiles]
  rfl

public theorem square_result (input : Int) :
    let x := BitVec.ofInt 32 input
    Variants.Signed.interpret 32 ": sq dup * ; sq" 5 [input] = .ok [(x * x).toInt] := by
  rw [interpret_eq square_compiles input (by decide)]
  change Concrete.Result.ok [(((BitVec.ofInt 32 input * BitVec.ofInt 32 input).setWidth 64).setWidth 32).toInt] = _
  simp

example : compile "+" = .error (.underflow .add) := by cbv

private meta def code (s : String) := (compile s).toOption.map Program.code

private meta def error (s : String) : Option Error :=
  match compile s with
  | .ok _ => none
  | .error e => some e

/-- Compare the ordinary signed reader and the VM specification on the compiled arguments. -/
private meta def agrees (s : String) (x expected : Int) : Bool :=
  match compile s with
  | .error _ => false
  | .ok p =>
    Variants.Signed.interpret 32 s p.fuel [x] == .ok [expected] &&
      ForthVM.spec p.code (BitVec.ofInt 32 x) == (BitVec.ofInt 32 expected).setWidth 64

#guard code "" = some 0
#guard code ": sq DUP * ;\nSq" = some 0x61
#guard agrees ": sq dup * ; sq" (-7) 49
#guard agrees ": sq dup * ; sq" 65536 0
#guard agrees "1 +" 2147483647 (-2147483648)
#guard agrees "7 swap -" 10 (-3)
#guard agrees "drop 0" 123 0
#guard agrees ": noop ; noop" (-1) (-1)

-- A call in a redefinition still targets the previous binding.
#guard agrees ": step 1 + ; : step step 2 * ; step" 3 8
#guard agrees ": dup dup + ; dup" 15 30
#guard agrees ": sq dup * ; : fourth sq sq ; fourth" 3 81

-- All eight slots are used, including the most significant bit of the argument.
#guard code "dup * dup * dup * drop 7" = some 0xf2616161
#guard agrees "dup * dup * dup * drop 7" 32 7

#guard error "nope" = some (.parse (.unknown "nope"))
#guard error ": f 1" = some (.parse (.missingEnd ";"))
#guard error "1 /" = some (.primitive .div)
#guard error ": unused over ;" = some (.primitive (.stack .over))
#guard error ": f if 1 else 2 then ; f" = some .branch
#guard error "-1 +" = some (.literal (-1))
#guard error "8 -" = some (.literal 8)
#guard error "4294967296 +" = some (.literal 4294967296)
#guard error "drop dup" = some (.underflow .dup)
#guard error "dup dup drop drop" = some .capacity
#guard error "drop" = some (.resultDepth 0)
#guard error "1" = some (.resultDepth 2)
#guard error ": sq dup * ; sq sq sq sq sq" = some (.tooLong 10)
#guard error ": loop recurse ; loop" = some .expansionLimit
#guard error ": a ; : b a a ; : c b b ; : d c c ; : e d d ; e e" = some .expansionLimit

end Silmaril.Wasm.Execution.ForthSource.Examples

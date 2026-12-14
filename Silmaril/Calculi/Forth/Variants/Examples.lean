module

public import Silmaril.Calculi.Forth.Variants.Thms
meta import Silmaril.Calculi.Forth.Variants.Defs

/-! # Signed Forth programs, overflow boundaries and observations -/

namespace Silmaril.Calculi.Forth.Variants

private meta def fact := ": fact dup 0= if drop 1 else dup 1 - recurse * then ; 6 fact"

#guard Concrete.interpret fact 150 = .ok [720]
#guard Signed.interpret 8 fact 150 = .ok [-48]
#guard Signed.interpret 32 fact 150 = .ok [720]

-- Overflow in the multiplications is harmless modulo 256.
#guard match Concrete.parse fact with
  | .ok p => Signed.safe 8 p 150 ⟨p.main, [], []⟩
  | .error _ => false

private meta def branch := ": f if 1 else 2 then ; 256 f"

#guard Concrete.interpret branch 16 = .ok [1]
#guard Signed.interpret 8 branch 16 = .ok [2]
#guard match Concrete.parse branch with
  | .ok p => !Signed.safe 8 p 16 ⟨p.main, [], []⟩
  | .error _ => false

#guard Signed.interpret 8 "127 1 + 0 <" 6 = .ok [-1]
#guard Signed.interpret 8 "256 0 = 7 -2 /" 7 = .ok [-3, -1]
#guard Signed.interpret 8 "-128 -1 /" 4 = .ok [-128]
#guard Signed.interpret 32 "2147483647 1 +" 4 = .ok [-2147483648]
#guard Signed.interpret 64 "-9223372036854775808 1 -" 4 = .ok [9223372036854775807]
#guard Signed.interpret 1 "0=" 2 [0] = .ok [-1]
#guard Signed.interpret 0 "9 dup =" 4 = .ok [0]

#guard Signed.interpret 8 "7 256 /" 3 = .fault .invalidOperand
#guard Signed.interpret 8 "swap" 1 [9] = .fault .underflow
#guard Signed.interpret 8 "missing" 0 = .parseError (.unknown "missing")
#guard Signed.interpret 8 ": loop recurse ; loop" 32 = .timeout
#guard Signed.interpret 8 ": f dup * ; 16 f" 5 = .timeout
#guard Signed.interpret 8 ": f dup * ; 16 f" 6 = .ok [0]

/-- No condition on the inputs or the width for this stack/ring program. -/
example (w : Nat) (x y : Int) :
    Signed.run w ⟨[], [.prim .mul, .prim (.stack .dup)]⟩ 3 [y, x] =
      some (.ok [BitVec.ofInt w (x * y), BitVec.ofInt w (x * y)]) := by
  rw [Signed.run_modular]
  rfl

end Silmaril.Calculi.Forth.Variants

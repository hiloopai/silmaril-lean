module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs

/-!
# Binary lambda calculus examples from Tromp

The terms use zero-based indices. The wire literals are transcribed or derived from
the sources identified in `docs/projects/computability/binary-lambda-paper-examples.md`.
-/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples

private def bits (digits : String)
    (_ : digits.toList.all (fun c => c == '0' || c == '1') = true := by decide) : List Bool :=
  digits.toList.map (· == '1')

/-- `I ≡ λx.x`, Dagstuhl §2.1. -/
def identity : Term := .lam (.var 0)
def identityBits : List Bool := bits "0010"

/-- `nil ≡ false ≡ λx y.y`, Dagstuhl §2.1. -/
def falseTerm : Term := .lam (.lam (.var 0))
def falseBits : List Bool := bits "000010"

/-- `[0] ≡ true ≡ λx y.x`, Dagstuhl §2.1. -/
def trueTerm : Term := .lam (.lam (.var 1))
def trueBits : List Bool := bits "0000110"

/-- `λx.x x`, Dagstuhl §2.4. -/
def selfApply : Term := .lam (.app (.var 0) (.var 0))
def selfApplyBits : List Bool := bits "00011010"

/-- `λx.false`, Dagstuhl §2.4. -/
def constantFalse : Term := .lam falseTerm
def constantFalseBits : List Bool := bits "00000010"

/-- `λx y z.z x y`, the pairing function in Tromp's web example. -/
def pair : Term := .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1))))
def pairBits : List Bool := bits "0000000101101110110"

/-- `Ω ≡ (λx.x x)(λx.x x)`, Dagstuhl §2.1. -/
def omega : Term := .app selfApply selfApply
def omegaBits : List Bool := bits "010001101000011010"

/-- `Y ≡ λf.((λx.x x)(λx.f (x x)))`, Dagstuhl §2.1. -/
def fixpointY : Term := .lam (.app selfApply (.lam (.app (.var 1) (.app (.var 0) (.var 0)))))
def fixpointYBits : List Bool := bits "0001000110100001110011010"

/-- The open term `λ3`, Dagstuhl §2.4, p. 5. -/
def freeIndex : Term := .lam (.var 3)
def freeIndexBits : List Bool := bits "0011110"

local notation:max "v[" n "]" => Term.var n
local infixl:70 " ⬝ " => Term.app
local prefix:65 "ƛ " => Term.lam

-- λb. a E₀ E₁. The arguments give the indices of e, c, a and t under λb.
private def interpreterCases (e c a t : Nat) : Term :=
  -- Both branches of E₀'s test are under its λx.
  let onAbstraction := v[c + 1] ⬝ (ƛ ƛ v[2] ⬝ (ƛ v[0] ⬝ v[1] ⬝ v[2]))
  let onApplication := v[e + 1] ⬝ (ƛ v[c + 2] ⬝ (ƛ v[2] ⬝ v[0] ⬝ (v[1] ⬝ v[0])))
  let e0 := v[e] ⬝ (ƛ v[1] ⬝ onAbstraction ⬝ onApplication)
  let onZero := v[c] ⬝ (ƛ v[0] ⬝ v[1])
  let onSuccessor := ƛ v[e + 1] ⬝ (ƛ v[c + 2] ⬝ (ƛ v[1] ⬝ (v[0] ⬝ v[3]))) ⬝ v[t + 1]
  let e1 := v[0] ⬝ onZero ⬝ onSuccessor
  ƛ v[a] ⬝ e0 ⬝ e1

/-- The 210-bit `E` in Dagstuhl Theorem 2. The body `M` is `λe c s. s (λa t. t (λb. a E₀ E₁))`.
The paper gives the form `(λx.x x)(λx.M (x x))`. -/
def dagstuhlInterpreter : Term :=
  let body := ƛ ƛ ƛ v[0] ⬝ (ƛ ƛ v[0] ⬝ interpreterCases 5 4 2 1)
  selfApply ⬝ (ƛ body ⬝ (v[0] ⬝ v[0]))

def dagstuhlInterpreterBits : List Bool := bits (
  "01000110100001000000011000000110000101111001111111000010111" ++
  "00111111100000011110000101101101110011111111000011111111000" ++
  "01011110100111010010110011111100001101100001011111111000011" ++
  "111111000011100110111101110011010")

private def omegaContinuation : Term := ƛ v[0] ⬝ omega

/-- The 236-bit `U ≡ E ⟨Ω⟩`, Dagstuhl §4.1. -/
def dagstuhlUniversal : Term := dagstuhlInterpreter ⬝ omegaContinuation

def dagstuhlUniversalBits : List Bool := bits (
  "01010001101000010000000110000001100001011110011111110000101" ++
  "11001111111000000111100001011011011100111111110000111111110" ++
  "00010111101001110100101100111111000011011000010111111110000" ++
  "11111111000011100110111101110011010000110010001101000011010")

/-- The 206-bit `E` in *Functional Bits* (2026), §2.5, Theorem 2. Its right operand is
`λx c s. s (λa t e c. t (λb. a E₀ E₁)) (x x) c`. -/
def revisedInterpreter : Term :=
  selfApply ⬝ (ƛ ƛ ƛ v[0] ⬝ (ƛ ƛ ƛ ƛ v[2] ⬝ interpreterCases 2 1 4 3) ⬝
    (v[2] ⬝ v[2]) ⬝ v[1])

def revisedInterpreterBits : List Bool := bits (
  "01000110100000000101011000000000011110000101111110011110000" ++
  "10111001111000000111100001011011011100111110000111110000101" ++
  "11101001110100101100111000011011000010111110000111110000111" ++
  "00110111101111100111101110110")

/-- The 232-bit `U` printed with its de Bruijn expression in Tromp's web example. -/
def revisedUniversal : Term := revisedInterpreter ⬝ omegaContinuation

def revisedUniversalBits : List Bool := bits (
  "0101000110100000000101011000000000011110000101111110011110" ++
  "0001011100111100000011110000101101101110011111000011111000" ++
  "0101111010011101001011001110000110110000101111100001111100" ++
  "0011100110111101111100111101110110000110010001101000011010")

end Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples

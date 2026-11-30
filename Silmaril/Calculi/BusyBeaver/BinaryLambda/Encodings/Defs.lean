module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs

/-!
# Church and Tromp encodings

Church numerals represent iteration. Tromp uses Scott numerals for list
indexing, with `[0] ≡ true`, `nil ≡ false` and data bit 0 represented by
`true`. See [Tromp, §§2.1–2.3](https://doi.org/10.4230/DagSemProc.06051.4).
-/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings

local notation:max "v[" n "]" => Term.var n
local infixl:70 " ⬝ " => Term.app
local prefix:65 "ƛ " => Term.lam

/-- `true ≡ λx y.x` and `false ≡ λx y.y`. -/
def boolean (value : Bool) : Term :=
  ƛ ƛ v[if value then 1 else 0]

/-- The Church numeral `λf x. fⁿ x`. -/
def church (n : Nat) : Term :=
  ƛ ƛ Nat.repeat (Term.app v[1]) n v[0]

/-- Church successor, `λn f x. f (n f x)`. -/
def churchSucc : Term := ƛ ƛ ƛ v[1] ⬝ (v[2] ⬝ v[1] ⬝ v[0])

/-- Church addition, `λm n f x. m f (n f x)`. -/
def churchAdd : Term := ƛ ƛ ƛ ƛ v[3] ⬝ v[1] ⬝ (v[2] ⬝ v[1] ⬝ v[0])

/-- Church multiplication, `λm n f x. m (n f) x`. -/
def churchMul : Term := ƛ ƛ ƛ ƛ v[3] ⬝ (v[2] ⬝ v[1]) ⬝ v[0]

/-- Tromp's Scott numerals, `[0] ≡ true` and `[n+1] ≡ λz s.s [n]`. -/
def scott : Nat → Term
  | 0 => boolean true
  | n + 1 => ƛ ƛ v[0] ⬝ scott n

/-- Scott successor, `λn z s.s n`. -/
def scottSucc : Term := ƛ ƛ ƛ v[0] ⬝ v[2]

/-- The pairing combinator `λx y k.k x y`. -/
def pair : Term := ƛ ƛ ƛ v[0] ⬝ v[2] ⬝ v[1]

/-- Tromp's tuple `⟨M,N⟩ ≡ λk.k M N`. The components are expected to be closed. -/
def pairValue (first second : Term) : Term := ƛ v[0] ⬝ first ⬝ second

/-- First projection, `λp.p true`. -/
def first : Term := ƛ v[0] ⬝ boolean true

/-- Second projection, `λp.p false`. -/
def second : Term := ƛ v[0] ⬝ boolean false

/-- A finite Tromp list of closed elements, using nested tuples and `nil ≡ false`. -/
def list : List Term → Term
  | [] => boolean false
  | head :: tail => pairValue head (list tail)

/-- A finite Tromp bit string. A Lean Boolean records the wire digit, so
`false` represents 0 and is encoded by the lambda term `true`. -/
def bitList (bits : List Bool) : Term := list (bits.map fun bit => boolean (!bit))

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings

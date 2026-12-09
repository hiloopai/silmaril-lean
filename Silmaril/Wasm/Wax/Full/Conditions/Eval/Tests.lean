module

import Silmaril.Wasm.Wax.Full.Conditions.Defs
import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
meta import Silmaril.Wasm.Wax.Full.Conditions.Defs
meta import Silmaril.Wasm.Wax.Full.FrontEnd.Defs

/-! # `scan` and `eval`: mixed comparisons and diagnostic order

Regression fixtures for the structurally total `scan` and `eval` (#8247). Each pins, for a
list of conditions:
* a well-formed list: the number of region combinations and the outcome vectors
  `configurations` keeps, in order (`1` true, `0` false, one digit per condition);
* an ill-formed list: the first diagnostic `scan` reports, scanning left to right.

Source fixtures go through the front end (its grammar compares a variable with a literal
only). AST fixtures cover the shapes the grammar cannot write: `=`/`!=` between boolean
sub-conditions, a literal on the left, two literals. The expected values were checked
equal to those of the `partial` definitions they replace, on every combination. -/

namespace Silmaril.Wasm.Wax.Full.Conditions.Eval.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

def modOf (cs : List String) : String :=
  String.join (cs.zipIdx.map fun (c, i) => s!"#[if({c})] \{ const g{i}: i32 = {i}; }\n")
def valid : List (List String) := [
  ["a", "not(a)", "all(a, b)", "any(a, not(b))", "all()", "any()"],
  ["t = \"wasi\"", "t != \"web\"", "any(t = \"x\", a)", "not(t = \"web\")"],
  ["v >= (1, 2, 0)", "v < (1, 0, 0)", "v = (2, 0, 0)", "v != (1, 2, 0)", "v <= (0, 0, 1)", "v > (3, 0, 0)", "all(v > (1, 0, 0), v < (1, 0, 1))"],
  ["all(a, t = \"wasi\", v >= (2, 0, 0))", "any(not(a), v >= (1, 2, 3), t != \"web\")", "all(not(v < (1, 0, 0)), any(t = \"x\", b))"]
]
def invalid : List (List String) := [
  ["x", "x = \"s\""], ["t < \"wasi\""], ["v = (1, 0, 0)", "v"],
  ["all(t = \"x\", t < \"y\", z = (1, 0, 0), z)"],
  ["t = \"x\"", "t = (1, 0, 0)", "u < \"q\""],
  ["v = (1, 0, 0)", "all(w, v = \"x\")"], ["any(a, t >= \"q\")", "a = \"r\""]
]
def L (s : String) : Located String := ⟨s, ⟨0, 0⟩⟩
def S (s : String) : Cond := .string ⟨s.toUTF8.toList, ⟨0, 0⟩⟩
def V (s : String) : Cond := .var (L s)
def asts : List (List Cond) := [
  [.cmp .eq (V "a") (V "b"), .cmp .ne (V "a") (.not (V "b")), .cmp .eq (.cmp .eq (V "t") (S "wasi")) (V "a")],
  [.cmp .eq (S "web") (V "t"), .cmp .ne (S "x") (V "t"), .cmp .lt (.version 1 0 0) (V "v"), .cmp .ge (.version 2 0 0) (V "v")],
  [.cmp .lt (.version 1 0 0) (.version 1 0 1), .cmp .eq (S "x") (S "x"), .cmp .ne (S "x") (S "y"), .cmp .le (.version 2 0 0) (.version 1 0 0)],
  [.cmp .lt (V "a") (V "b")], [.cmp .lt (S "a") (S "b")], [.cmp .eq (.and []) (S "s")],
  [.version 1 0 0], [.not (S "s")], [.cmp .eq (V "a") (V "b"), .cmp .eq (V "a") (.version 1 0 0)],
  [.cmp .eq (.cmp .lt (V "a") (V "b")) (V "c")]
]
def bits (l : List Bool) : String := String.join (l.map fun b => if b then "1" else "0")

/-- What a list of conditions gives: the first diagnostic, or the combination count and
the kept outcome vectors. -/
def result (conds : List Cond) : String ⊕ (Nat × List String) :=
  match conds.foldlM scan [] with
  | .error e => .inl e
  | .ok vs =>
    match configurations vs conds with
    | .ok cs => .inr (combinations vs, cs.map (bits ∘ outcomes vs conds))
    | .error _ => .inl "resource exit"

def src (cs : List String) : String ⊕ (Nat × List String) :=
  match frontEndString {} (modOf cs) with
  | .ok m => result (collect m)
  | .error _ => .inl "parse error"

-- Source, well-formed: booleans; strings; versions (dense gaps); all three mixed.
#guard src (valid[0]!) == .inr (4, ["010110", "100110", "010010", "101110"])
#guard src (valid[1]!) == .inr (8, ["1101", "0000", "0111", "0101", "1111", "0010"])
#guard src (valid[2]!) == .inr (13, ["0001000", "0101000", "1001000", "0101100", "0001001", "1000000", "1011000", "1001010"])
#guard src (valid[3]!) == .inr (112, ["010", "011", "000", "110", "001", "111"])
-- Source, ill-formed: the first diagnostic, left to right across and within conditions.
#guard src (invalid[0]!) == .inl "Variable $x is used with inconsistent types."
#guard src (invalid[1]!) == .inl "Strings can only be compared with = or <> in a condition."
#guard src (invalid[2]!) == .inl "Variable $v is used with inconsistent types."
#guard src (invalid[3]!) == .inl "Strings can only be compared with = or <> in a condition."
#guard src (invalid[4]!) == .inl "Variable $t is used with inconsistent types."
#guard src (invalid[5]!) == .inl "Variable $v is used with inconsistent types."
#guard src (invalid[6]!) == .inl "Strings can only be compared with = or <> in a condition."
-- AST: iff/xor between sub-conditions, literals on the left, two literals; ill-formed shapes.
#guard result (asts[0]!) == .inr (8, ["110", "001", "000", "111"])
#guard result (asts[1]!) == .inr (15, ["1101", "0001", "0101", "1111", "0011", "0111", "1110", "0010", "0110"])
#guard result (asts[2]!) == .inr (1, ["1110"])
#guard result (asts[3]!) == .inl "This comparison in a condition is not supported."
#guard result (asts[4]!) == .inl "Strings can only be compared with = or <> in a condition."
#guard result (asts[5]!) == .inl "This comparison in a condition is not supported."
#guard result (asts[6]!) == .inl "This condition should be a boolean."
#guard result (asts[7]!) == .inl "This condition should be a boolean."
#guard result (asts[8]!) == .inl "Variable $a is used with inconsistent types."
#guard result (asts[9]!) == .inl "This comparison in a condition is not supported."

end Silmaril.Wasm.Wax.Full.Conditions.Eval.Tests

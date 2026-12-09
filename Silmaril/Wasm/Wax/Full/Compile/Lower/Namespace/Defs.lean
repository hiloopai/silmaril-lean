module

@[expose] public section

/-! # Name allocation (`Namespace`)

`src/lib-conversion/namespace.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-conversion/namespace.ml)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). A namespace hands out unique names.
A name already taken, or a reserved Wax keyword, gets the first free `_i` suffix,
counting from the name's last suffix (`x`, `x_2`, `x_3`, …). The lowering uses one
namespace per function for its locals; the decompiler uses namespaces for every
name it invents.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

/-- `reserved_words`: the Wax bare-word keywords. -/
def reservedWords : List String :=
  ["as", "become", "br", "br_if", "br_on_cast", "br_on_cast_fail", "br_on_non_null",
   "br_on_null", "br_table", "catch", "const", "cont", "data", "dispatch", "do", "elem",
   "else", "fn", "describes", "descriptor", "inf", "if", "import", "is", "let", "loop",
   "match", "memory", "mut", "nan", "nop", "null", "pagesize", "on", "open", "rec",
   "return", "shared", "suspend", "table", "tag", "throw", "throw_ref", "try",
   "try_legacy", "type", "unreachable", "while"]

/-- A namespace: each taken name with the last suffix index used for it. -/
structure Namespace where
  existing : List (String × Nat)
  deriving Inhabited

/-- `make ()`: a namespace with the keywords reserved. -/
def Namespace.make (reserved : List String := reservedWords) : Namespace :=
  ⟨reserved.map (·, 1)⟩

/-- `add_indexed`: the first free `x_i` from `i`. Fuel: at most one try per taken name. -/
def Namespace.addIndexed (ns : Namespace) (x : String) (i : Nat) : String × Namespace :=
  go (ns.existing.length + 1) i
where
  go : Nat → Nat → String × Namespace
    | 0, i => (s!"{x}_{i}", ⟨(s!"{x}_{i}", 1) :: (x, i) :: ns.existing⟩)
    | n + 1, i =>
      let y := s!"{x}_{i}"
      if (ns.existing.lookup y).isSome then go n (i + 1)
      else (y, ⟨(y, 1) :: (x, i) :: ns.existing⟩)

/-- `add`: register `x`, renaming it if taken. -/
def Namespace.add (ns : Namespace) (x : String) : String × Namespace :=
  match ns.existing.lookup x with
  | some i => ns.addIndexed x (i + 1)
  | none => (x, ⟨(x, 1) :: ns.existing⟩)

end Silmaril.Wasm.Wax.Full.Lower

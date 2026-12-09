module

@[expose] public section

/-! # Choosing Wax identifiers for Wasm indices

The decompiler names every entity it prints: a function, global, type, local, label, field,
and so on. This file chooses those names. The candidates are the `name` section entry
(`Names.Section`), then an export name, then a deterministic default. A namespace keeps
the chosen names valid, clear of keywords and pairwise distinct, so an index can be
recovered from its name.

Reference: ocsigen/wax `v0.3.0` (commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):

* `src/lib-conversion/namespace.ml`: reserved words, and `add`, which suffixes a taken
  name to `x_2`, `x_3`, and so on;
* `src/lib-conversion/from_wasm.ml`:
  * `Sequence.register'` picks the candidate. An explicit id is used if it is a valid
    identifier, and renamed if it is a keyword. The first export is used if it is valid
    and not a keyword. Otherwise the default is used.
  * `LabelStack.push` and `sanitize_identifier` handle labels.
  * The namespace layout is in `convert`.
* `src/lib-wax/typing.ml`: `reserved_type_names`.

Identifier validity is a parameter (`Policy`). The Wax instance `Policy.wax`
(`Names.WaxPolicy.Thms`) uses `Full.Identifier.isValid`, Unicode
`XID_Start`/`XID_Continue`. `Policy.ascii` is a smaller proved instance.

## Differences from upstream

* Suffixes are the least free `c_n` with `n ≥ 2`. Upstream keeps a counter per base name.
  The two agree whenever every name is requested through the namespace.
* Within one index space, names are given in index order. Upstream first claims the source
  names of locals (`claim_name`), so a default cannot take a later source name.
  `assign` takes the requests in whatever order the caller gives them, so a caller can
  do the same.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Names

/-! ## Policies -/

/-- What counts as an identifier. Suffixing `_n` to an identifier must keep it one. -/
structure Policy where
  valid : String → Bool
  valid_suffix : ∀ (s : String) (n : Nat), valid s = true → valid (s ++ "_" ++ toString n) = true

/-- ASCII letters. -/
def asciiLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- Wax's ASCII identifier characters after the first: letters, digits, `_` and `'`
(`lexer.ml`). -/
def asciiIdChar (c : Char) : Bool := asciiLetter c || ('0' ≤ c && c ≤ '9') || c == '_' || c == '\''

/-- The ASCII Wax identifiers. Either a letter, or `_` followed by at least one more
character; then letters, digits, `_` and `'`. Each of these is also a Wax identifier
(`Identifier.is_valid`). -/
def asciiValidChars : List Char → Bool
  | [] => false
  | c :: rest => (asciiLetter c || (c == '_' && !rest.isEmpty)) && rest.all asciiIdChar

/-! ## Reserved words -/

/-- The Wax bare-word keywords (`Namespace.reserved_words`). -/
def waxKeywords : List String :=
  ["as", "become", "br", "br_if", "br_on_cast", "br_on_cast_fail", "br_on_non_null",
   "br_on_null", "br_table", "catch", "const", "cont", "data", "dispatch", "do", "elem",
   "else", "fn", "describes", "descriptor", "inf", "if", "import", "is", "let", "loop",
   "match", "memory", "mut", "nan", "nop", "null", "pagesize", "on", "open", "rec", "return",
   "shared", "suspend", "table", "tag", "throw", "throw_ref", "try", "try_legacy", "type",
   "unreachable", "while"]

/-- The built-in type names a type may not take (`Typing.reserved_type_names`). -/
def waxTypeNames : List String :=
  ["i32", "i64", "f32", "f64", "v128", "i8", "i16", "i32_s", "i32_u", "i32_s_strict",
   "i32_u_strict", "i64_s", "i64_u", "i64_s_strict", "i64_u_strict", "f32_s", "f32_u",
   "f64_s", "f64_u", "any", "array", "eq", "exn", "extern", "func", "i31", "nocont", "noexn",
   "noextern", "nofunc", "none", "struct", "atomic"]

/-- The kinds of namespace (`Namespace.make ~kind`). -/
inductive Kind where
  /-- Module entities, locals, fields and tags: the keywords are reserved. -/
  | regular
  /-- Types: the keywords and the built-in type names. -/
  | type
  /-- Labels: nothing reserved. -/
  | label
  deriving DecidableEq, Repr

/-- The words a namespace of this kind never hands out. -/
def Kind.reserved : Kind → List String
  | .regular => waxKeywords
  | .type => waxKeywords ++ waxTypeNames
  | .label => []

/-! ## Freshening -/

/-- `c_n`. -/
def suffixed (c : String) (n : Nat) : String := c ++ "_" ++ toString n

/-- `c` if it is not taken, otherwise the least `c_n` (`n ≥ 2`) not taken. One of the
first `taken.length + 1` suffixes is always free (`freshen_not_mem`). -/
def freshen (c : String) (taken : List String) : String :=
  if c ∈ taken then
    match (List.range' 2 (taken.length + 1)).find? (fun n => suffixed c n ∉ taken) with
    | some n => suffixed c n
    | none => suffixed c (taken.length + 2)
  else c

/-- Give each candidate, in order, a name not in `taken` and not given before. -/
def allocate (taken : List String) : List String → List String
  | [] => []
  | c :: cs =>
    let n := freshen c taken
    n :: allocate (n :: taken) cs

/-! ## Candidates -/

/-- What is known about one entity: its `name` section entry and its export names. -/
structure Request where
  source : Option String := none
  exports : List String := []
  deriving Repr

/-- The name to try for an entity (`Sequence.register'`). A valid source name is used even
if it is reserved, and is then suffixed. The first export is used only if it is valid and
not reserved. Otherwise `default` is used. -/
def candidate (P : Policy) (k : Kind) (default : String) (r : Request) : String :=
  match r.source with
  | some s => if P.valid s then s else fromExports
  | none => fromExports
where
  /-- The first export, if usable, else the default. -/
  fromExports : String :=
    match r.exports with
    | e :: _ => if P.valid e && !k.reserved.contains e then e else default
    | [] => default

/-- Names for one index space: entry `i` names index `i`. The names avoid the kind's
reserved words and `avoid` (for locals, the module names the function body uses). -/
def assign (P : Policy) (k : Kind) (avoid : List String) (default : String)
    (reqs : List Request) : List String :=
  allocate (k.reserved ++ avoid) (reqs.map (candidate P k default))

/-- The index a name stands for in an index space's names. -/
def indexOf? (names : List String) (s : String) : Option Nat :=
  if s ∈ names then some (names.idxOf s) else none

/-! ## Labels -/

/-- The rewriting step of `sanitize`, before the final validity check. -/
def sanitizeAscii (cs : List Char) : Option String :=
  if cs.isEmpty || cs.any (fun c => c.toNat ≥ 0x80) || adjacentRejects cs then none
  else
    let mapped := cs.map (fun c => if asciiIdChar c then c else '_')
    match mapped with
    | c :: _ =>
      if ('0' ≤ c && c ≤ '9') || c == '\'' then some (String.ofList ('_' :: mapped))
      else some (String.ofList mapped)
    | [] => none
where
  /-- Two non-identifier characters next to each other. -/
  adjacentRejects : List Char → Bool
    | a :: b :: rest => (!asciiIdChar a && !asciiIdChar b) || adjacentRejects (b :: rest)
    | _ => false

/-- `sanitize_identifier`. A valid name is kept. Otherwise, if the name is ASCII, every
character that is not an identifier character becomes `_`, and `_` is prefixed when the
result starts with a digit or `'`. There is no result when the name is empty or has two
such characters next to each other. A non-ASCII character counts as such a pair: upstream
maps bytes, and the character has at least two. -/
def sanitize (P : Policy) (s : String) : Option String :=
  if P.valid s then some s else (sanitizeAscii s.toList).filter P.valid

/-- The labels in scope, innermost first. Branch depth `d` targets entry `d`. -/
abbrev LabelStack := List String

/-- Enter a block (`LabelStack.push`): name it after its source label if that can be made
valid, otherwise `l`, freshened against every enclosing label. -/
def LabelStack.push (P : Policy) (st : LabelStack) (source : Option String) : String × LabelStack :=
  let c := (source.bind (sanitize P)).getD "l"
  let n := freshen c st
  (n, n :: st)

/-- The branch depth a label name stands for. -/
def LabelStack.depth? (st : LabelStack) (s : String) : Option Nat := indexOf? st s

end Silmaril.Wasm.Wax.Full.Decompile.Names

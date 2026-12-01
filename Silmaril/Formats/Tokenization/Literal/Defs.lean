module

public import Silmaril.Formats.Tokenization.Defs
public import Init.Data.String.Basic

/-! # Literal dictionaries

A dictionary maps exact words to payloads. The empty word is a legal key, and a
word and its proper extensions may all have entries. Each trie edge consumes
one symbol. UTF-8 lowering inserts complete encoded keys into a byte trie.

The outer option in a lookup records presence. In a dictionary with payload
type `Option τ`, `some none` is an entry.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Literal

universe u v

abbrev WordSet (κ : Type u) := κ → Prop
abbrev StringSet := WordSet String
abbrev ByteSet := WordSet Bytes
abbrev Lookup (κ : Type u) (τ : Type v) := κ → Option τ

namespace WordSet

variable {κ : Type u}

def Included (s t : WordSet κ) : Prop := ∀ k, s k → t k
def union (s t : WordSet κ) : WordSet κ := fun k => s k ∨ t k
def inter (s t : WordSet κ) : WordSet κ := fun k => s k ∧ t k
def diff (s t : WordSet κ) : WordSet κ := fun k => s k ∧ ¬ t k

end WordSet

namespace Lookup

variable {κ : Type u} {τ : Type v}

/-- Erase payloads and retain exactly the keys with entries. -/
def domain (f : Lookup κ τ) : WordSet κ := fun k => (f k).isSome

/-- Inclusion of key and payload pairs. -/
def Included (f g : Lookup κ τ) : Prop := ∀ k v, f k = some v → g k = some v

/-- Left-biased union. At a shared key the left payload wins. -/
def union (f g : Lookup κ τ) : Lookup κ τ := fun k => (f k).or (g k)

/-- Keep left entries at keys also present on the right. -/
def interKeys (f g : Lookup κ τ) : Lookup κ τ :=
  fun k => (f k).filter fun _ => (g k).isSome

/-- Keep entries with the same key and the same payload on both sides. -/
def interAgree [DecidableEq τ] (f g : Lookup κ τ) : Lookup κ τ :=
  fun k => (f k).filter fun v => decide (g k = some v)

/-- Keep left entries whose keys are absent on the right. -/
def diffKeys (f g : Lookup κ τ) : Lookup κ τ :=
  fun k => (f k).filter fun _ => !(g k).isSome

end Lookup

/-- A finite trie with an association list of outgoing edges at each node.
Raw nodes use the first occurrence of any repeated edge label. -/
inductive SparseTrie (α : Type u) (τ : Type v) where
  | node (terminal : Option τ) (children : List (α × SparseTrie α τ))

abbrev CharTrie := SparseTrie Char
abbrev ByteTrie := SparseTrie UInt8

namespace SparseTrie

variable {α : Type u} {τ : Type v}

def empty : SparseTrie α τ := .node none []

def terminal : SparseTrie α τ → Option τ
  | .node value _ => value

def child? [BEq α] : SparseTrie α τ → α → Option (SparseTrie α τ)
  | .node _ children, a => (children.find? fun entry => entry.1 == a).map Prod.snd

/-- Follow the whole key and return the terminal payload. -/
def lookup [BEq α] (t : SparseTrie α τ) : Lookup (List α) τ
  | [] => t.terminal
  | a :: as => (t.child? a).bind fun child => child.lookup as

def words [BEq α] (t : SparseTrie α τ) : WordSet (List α) := t.lookup.domain

/-- Write a terminal, replacing the old payload at the exact key. Preserve
the other edges, retaining one edge for the label being updated. -/
def insert [BEq α] (t : SparseTrie α τ) (key : List α) (value : τ) : SparseTrie α τ :=
  match key, t with
  | [], .node _ children => .node (some value) children
  | a :: as, .node old children =>
    let child := (t.child? a).getD empty
    .node old ((a, child.insert as value) :: children.filter fun entry => !(entry.1 == a))

/-- Build a finite trie from entries. The first payload for each key wins. -/
def ofEntries [BEq α] (entries : List (List α × τ)) : SparseTrie α τ :=
  entries.foldr (fun (key, value) t => t.insert key value) empty

/-- Candidate terminal paths, including paths behind shadowed edges. -/
private def paths : SparseTrie α τ → List (List α)
  | .node value children =>
    (value.toList.map fun _ => []) ++
      children.attach.flatMap fun ⟨(a, child), _h⟩ =>
        (paths child).map (a :: ·)
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem _h
  simp_wf
  simp at hlt
  omega

/-- Enumerate the lookup graph. Repeated paths can occur on raw nodes with
duplicate edges, but every emitted pair agrees with lookup. -/
@[no_expose] def entries [BEq α] (t : SparseTrie α τ) : List (List α × τ) :=
  (paths t).filterMap fun key => (t.lookup key).map (key, ·)

/-- Retain exactly the entries satisfying the given test. -/
def filter [BEq α] (t : SparseTrie α τ) (keep : List α → τ → Bool) : SparseTrie α τ :=
  ofEntries (t.entries.filter fun (key, value) => keep key value)

/-- Forget the payloads while preserving all terminal keys. -/
def erase [BEq α] (t : SparseTrie α τ) : SparseTrie α Unit :=
  ofEntries (t.entries.map fun (key, _) => (key, ()))

/-- Merge entries, choosing the left payload at any shared key. -/
def union [BEq α] (t u : SparseTrie α τ) : SparseTrie α τ :=
  ofEntries (t.entries ++ u.entries)

def interKeys [BEq α] (t u : SparseTrie α τ) : SparseTrie α τ :=
  t.filter fun key _ => (u.lookup key).isSome

def interAgree [BEq α] [DecidableEq τ] (t u : SparseTrie α τ) : SparseTrie α τ :=
  t.filter fun key value => decide (u.lookup key = some value)

def diffKeys [BEq α] (t u : SparseTrie α τ) : SparseTrie α τ :=
  t.filter fun key _ => !(u.lookup key).isSome

/-- Extensional equality for maps, including all terminal payloads. -/
def mapSetoid [BEq α] : Setoid (SparseTrie α τ) where
  r t u := t.lookup = u.lookup
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Extensional equality after erasing payloads. -/
def setSetoid [BEq α] : Setoid (SparseTrie α τ) where
  r t u := t.words = u.words
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

abbrev MapQuotient (α : Type u) (τ : Type v) [BEq α] := Quotient (mapSetoid (α := α) (τ := τ))
abbrev SetQuotient (α : Type u) (τ : Type v) [BEq α] := Quotient (setSetoid (α := α) (τ := τ))

def MapQuotient.lookup [BEq α] : MapQuotient α τ → Lookup (List α) τ :=
  Quotient.lift SparseTrie.lookup fun _ _ h => h

def SetQuotient.words [BEq α] : SetQuotient α τ → WordSet (List α) :=
  Quotient.lift SparseTrie.words fun _ _ h => h

end SparseTrie

/-- A total functional-child reference. Each transition consumes one byte. -/
inductive FunctionalByteTrie (τ : Type v) where
  | node (terminal : Option τ) (child : UInt8 → Option (FunctionalByteTrie τ))

namespace FunctionalByteTrie

variable {τ : Type v}

def terminal : FunctionalByteTrie τ → Option τ
  | .node value _ => value

def child? : FunctionalByteTrie τ → UInt8 → Option (FunctionalByteTrie τ)
  | .node _ children => children

def lookup (t : FunctionalByteTrie τ) : Lookup Bytes τ
  | [] => t.terminal
  | b :: bs => (t.child? b).bind fun child => child.lookup bs

def words (t : FunctionalByteTrie τ) : ByteSet := t.lookup.domain

end FunctionalByteTrie

namespace ByteTrie

variable {τ : Type v}

/-- The token family whose spellings are the keys mapped to each payload.
Use this family with the named `Tokenization.toBytesLike` adapter. -/
def family (t : ByteTrie τ) : Family τ := fun value key => t.lookup key = some value

/-- Interpret the first matching sparse edge as the functional child. -/
def toFunctional : ByteTrie τ → FunctionalByteTrie τ
  | .node terminal children => .node terminal fun b =>
    match _h : children.find? (fun entry => entry.1 == b) with
    | none => none
    | some (_, child) => some (toFunctional child)
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some _h)
  simp_wf
  simp at hlt
  omega

end ByteTrie

/-- The list view of Lean's UTF-8 bytes. -/
def utf8 (s : String) : Bytes := s.toUTF8.data.toList

/-- The exact UTF-8 image of a string set. -/
def utf8Image (s : StringSet) : ByteSet := fun bs => ∃ w, s w ∧ utf8 w = bs

/-- Transport a lookup along UTF-8. Ill-formed byte keys have no entry. -/
def utf8Lookup {τ : Type v} (f : Lookup String τ) : Lookup Bytes τ :=
  fun bs => (String.fromUTF8? bs.toByteArray).bind f

namespace CharTrie

variable {τ : Type v}

def ofEntries (entries : List (String × τ)) : CharTrie τ :=
  SparseTrie.ofEntries (entries.map fun (key, value) => (key.toList, value))

def lookup (t : CharTrie τ) : Lookup String τ := fun key => SparseTrie.lookup t key.toList

def words (t : CharTrie τ) : StringSet := t.lookup.domain

/-- Build a sparse byte trie by UTF-8 encoding every terminal key. -/
def lower (t : CharTrie τ) : ByteTrie τ :=
  SparseTrie.ofEntries (t.entries.map fun (key, value) => (utf8 (String.ofList key), value))

end CharTrie

end Silmaril.Formats.Tokenization.Literal

end

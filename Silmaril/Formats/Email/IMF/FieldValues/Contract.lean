module

/-! # Whole-span lexical interface for RFC 5322 field bodies

Each witness assembles its original octets from fixed punctuation, checked
field-specific tokens and leaves supplied by the shared IMF grammar.
The receiving language admits each modern lexical reading with its meaning.
-/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.FieldValues

abbrev Octets := List UInt8

inductive Profile where
  | modern | receive
  deriving DecidableEq, Repr

/-- RFC 5322 §§3.2–3.4. `word` includes both atom and quoted-string.
Whitespace leaves return empty content. See the adapter contract in README.md. -/
inductive Terminal where
  | vchar | fws | cfws | word | dotAtomText | dtext | localPart | domain | addrSpec | angleAddr
  deriving DecidableEq, Repr

/-- A relation on an entire source slice and its interpreted content.
`extra` supplies any additional lexical readings available on receipt. -/
structure Lexicon where
  modern : Terminal → Octets → Octets → Prop
  extra : Terminal → Octets → Octets → Prop

def Lexicon.reads (L : Lexicon) (p : Profile) (k : Terminal) (src value : Octets) : Prop :=
  L.modern k src value ∨ (p = .receive ∧ L.extra k src value)

structure Lexeme where
  source : Octets
  content : Octets
  deriving DecidableEq, Repr

structure Claim where
  kind : Terminal
  token : Lexeme
  deriving DecidableEq, Repr

/-- A production contributes bytes, lexical obligations on those very bytes,
and an indication of whether it used any §4-only constructor. -/
structure Surface where
  bytes : Octets
  claims : List Claim := []
  obsolete : Bool := false

namespace Surface

def raw (bs : Octets) : Surface := { bytes := bs }

def lex (k : Terminal) (t : Lexeme) : Surface :=
  { bytes := t.source, claims := [⟨k, t⟩] }

def fws (bs : Octets) := lex .fws ⟨bs, []⟩
def cfws (bs : Octets) := lex .cfws ⟨bs, []⟩

def optional {α : Type} (f : α → Surface) : Option α → Surface
  | none => raw []
  | some a => f a

def append (a b : Surface) : Surface :=
  ⟨a.bytes ++ b.bytes, a.claims ++ b.claims, a.obsolete || b.obsolete⟩

instance : Append Surface := ⟨append⟩

def concat (xs : List Surface) : Surface := xs.foldr append (raw [])

def obs (s : Surface) : Surface := { s with obsolete := true }

def Valid (s : Surface) (L : Lexicon) (p : Profile) : Prop :=
  (s.obsolete = false ∨ p = .receive) ∧
  ∀ c ∈ s.claims, L.reads p c.kind c.token.source c.token.content

end Surface

/-- The message grammar supplies the field body after the colon, before its
terminating CRLF, with folds intact. Equality is on the complete octet list. -/
structure Production (W V : Type) where
  surface : W → Surface
  interpret? : W → Option V

namespace Production

variable {W V : Type}

/-- ABNF alone, including the selected lexical grammar. -/
def Syntax (g : Production W V) (L : Lexicon) (p : Profile) (src : Octets) : Prop :=
  ∃ w, (g.surface w).bytes = src ∧ (g.surface w).Valid L p

/-- Syntax plus successful interpretation (including date validity). -/
def Reads (g : Production W V) (L : Lexicon) (p : Profile) (src : Octets) (v : V) : Prop :=
  ∃ w, (g.surface w).bytes = src ∧ (g.surface w).Valid L p ∧ g.interpret? w = some v

end Production

end Silmaril.Formats.Email.IMF.FieldValues

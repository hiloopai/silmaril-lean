module

public import Silmaril.Formats.Email.IMF.Message.Thms
public import Silmaril.Formats.Email.IMF.I18n.Defs

/-! # RFC 5322 source, significant octets and lexical alphabets -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Wire

open FieldValues
variable {α : Type}

inductive Encoding where
  | ascii | utf8
  deriving DecidableEq, Repr

def specials : Octets := "()<>[]:;@\\,.\"".toUTF8.data.toList

def asciiChar : I18n.Rule → UInt8 → Bool
  | .vchar, b => vchar b
  | .atext, b => vchar b && !specials.contains b
  | .ctext, b => vchar b && !(b == 40 || b == 41 || b == 92)
  | .qtext, b => vchar b && !(b == 34 || b == 92)
  | .dtext, b => vchar b && !(b == 91 || b == 92 || b == 93)
  | .text, b => 0 < b && b ≤ 127 && b != 10 && b != 13
  | .ftext, b => vchar b && b != 58

def asciiCharacter (k : I18n.Rule) : Octets → Bool
  | [b] => asciiChar k b
  | _ => false

def asciiAlphabet : I18n.Lexicon := fun k => {s | asciiCharacter k s}

/-- One entire character of the chosen lexical class. RFC 6532 adds exactly
one RFC 3629 multibyte scalar and keeps field names ASCII. -/
def character (e : Encoding) (k : I18n.Rule) (s : Octets) : Bool :=
  asciiCharacter k s ||
    (e == .utf8 && k != .ftext && I18n.takeNonAscii? s == some (s, []))

def obsCtl (b : UInt8) : Bool :=
  (1 ≤ b && b ≤ 8) || b == 11 || b == 12 || (14 ≤ b && b ≤ 31) || b == 127

/-- Evaluating a finite syntax witness gives two separate octet sequences.
Only checked witnesses permitted in the requested profile give readings. -/
structure Piece where
  source : Octets
  value : Octets
  ok : Bool := true
  obsolete : Bool := false
  deriving DecidableEq, Repr

namespace Piece

def literal (bs : Octets) : Piece := ⟨bs, bs, true, false⟩

def join (a b : Piece) : Piece :=
  ⟨a.source ++ b.source, a.value ++ b.value, a.ok && b.ok, a.obsolete || b.obsolete⟩

instance : Append Piece := ⟨join⟩

def concat (xs : List Piece) := xs.foldr join (literal [])
def optional (f : α → Piece) (x : Option α) := x.elim (literal []) f
def hide (a : Piece) := { a with value := [] }
def obs (a : Piece) := { a with obsolete := true }
def valid (a : Piece) (p : Profile) := a.ok && (!a.obsolete || p == .receive)

def Reads (a : Piece) (p : Profile) (s v : Octets) : Prop :=
  a.valid p ∧ a.source = s ∧ a.value = v

instance (a p s v) : Decidable (Reads a p s v) := by unfold Reads; infer_instance

end Piece

/-- Prefix WSP and the nonempty WSP after each CRLF. One fold may have an
empty prefix. EID 1908 permits further folds on receipt. -/
structure Folding where
  initial : Octets
  folds : List Octets
  deriving DecidableEq, Repr

def Folding.piece (f : Folding) : Piece :=
  ⟨f.initial ++ f.folds.flatMap ([13, 10] ++ ·), f.initial ++ f.folds.flatten,
    !(f.initial.isEmpty && f.folds.isEmpty) && f.initial.all wsp &&
      f.folds.all (fun s => !s.isEmpty && s.all wsp), f.folds.length > 1⟩

/-- An unescaped character or a quoted-pair, with its complete operand. -/
inductive Content where
  | plain (s : Octets)
  | escaped (s : Octets)
  deriving DecidableEq, Repr

inductive ContentClass where
  | ctext | qtext | dtext
  deriving DecidableEq

def ContentClass.rule : ContentClass → I18n.Rule
  | .ctext => .ctext
  | .qtext => .qtext
  | .dtext => .dtext

def quotedPair (e : Encoding) (s : Octets) : Piece :=
  let old := match s with
    | [b] => b == 0 || obsCtl b || b == 10 || b == 13
    | _ => false
  ⟨92 :: s, s, character e .vchar s || (s.length == 1 && s.any wsp) || old, old⟩

def Content.piece (e : Encoding) (k : ContentClass) : Content → Piece
  | .plain s =>
    let old := s.length == 1 && s.any obsCtl
    ⟨s, s, character e k.rule s || old, old⟩
  | .escaped s =>
    let pair := quotedPair e s
    if k == .dtext then pair.obs else pair

end Silmaril.Formats.Email.IMF.Wire

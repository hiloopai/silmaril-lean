module

public import Silmaril.Formats.Email.IMF.Wire.Octets

/-! # Structured lexical productions, on original octets -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.Wire

open FieldValues
variable {α : Type}
open Piece (literal concat optional)

def enclosed (left right : UInt8) (p : Piece) : Piece :=
  (literal [left]).hide ++ p ++ (literal [right]).hide

/-- The interior of one comment. Each nested branch represents an entire
parenthesized comment, so nesting depth has no implementation bound. -/
inductive CommentBody where
  | end_ (trailing : Option Folding)
  | char (before : Option Folding) (c : Content) (rest : CommentBody)
  | nested (before : Option Folding) (inside rest : CommentBody)

def CommentBody.piece (e : Encoding) : CommentBody → Piece
  | .end_ ws => optional Folding.piece ws
  | .char ws c rest => optional Folding.piece ws ++ c.piece e .ctext ++ rest.piece e
  | .nested ws inside rest =>
    optional Folding.piece ws ++ enclosed 40 41 (inside.piece e) ++ rest.piece e

inductive CFWS where
  | fws (ws : Folding)
  | comments (first : Option Folding × CommentBody)
      (rest : List (Option Folding × CommentBody)) (trailing : Option Folding)

def CFWS.piece (e : Encoding) : CFWS → Piece
  | .fws ws => ws.piece.hide
  | .comments first rest ws =>
    (concat ((first :: rest).map fun (before, c) =>
      optional Folding.piece before ++ enclosed 40 41 (c.piece e)) ++ optional Folding.piece ws).hide

structure Padded (α : Type) where
  before : Option CFWS
  core : α
  after : Option CFWS

def Padded.piece (e : Encoding) (f : α → Piece) (a : Padded α) : Piece :=
  optional (CFWS.piece e) a.before ++ f a.core ++ optional (CFWS.piece e) a.after

/-- One nonempty run of atext, with scalar boundaries for RFC 6532. -/
structure AtomText where
  first : Octets
  rest : List Octets

def AtomText.piece (e : Encoding) (a : AtomText) : Piece :=
  let cs := a.first :: a.rest
  ⟨cs.flatten, cs.flatten, cs.all (character e .atext), false⟩

structure Dotted (α : Type) where
  first : α
  rest : List α
  deriving DecidableEq, Repr

def Dotted.piece (f : α → Piece) (xs : Dotted α) : Piece :=
  f xs.first ++ concat (xs.rest.map fun a => literal [46] ++ f a)

/-- The repeated interior shared by quoted-string and domain-literal. -/
structure Interior where
  chars : List (Option Folding × Content)
  trailing : Option Folding

def Interior.piece (e : Encoding) (k : ContentClass) (i : Interior) : Piece :=
  concat (i.chars.map fun (ws, c) => optional Folding.piece ws ++ c.piece e k) ++
    optional Folding.piece i.trailing

inductive WordCore where
  | atom (text : AtomText)
  | quoted (inside : Interior)

def WordCore.piece (e : Encoding) : WordCore → Piece
  | .atom a => a.piece e
  | .quoted i => enclosed 34 34 (i.piece e .qtext)

abbrev Word := Padded WordCore
def wordPiece (e : Encoding) : Word → Piece := Padded.piece e (WordCore.piece e)

inductive LocalPart where
  | dotAtom (a : Padded (Dotted AtomText))
  | quoted (q : Padded Interior)
  | obsolete (parts : Dotted Word)

def LocalPart.piece (e : Encoding) : LocalPart → Piece
  | .dotAtom a => a.piece e (Dotted.piece (AtomText.piece e))
  | .quoted q => q.piece e fun i => enclosed 34 34 (i.piece e .qtext)
  | .obsolete parts => (parts.piece (wordPiece e)).obs

inductive Domain where
  | dotAtom (a : Padded (Dotted AtomText))
  | literal (inside : Padded Interior)
  | obsolete (parts : Dotted (Padded AtomText))

def Domain.piece (e : Encoding) : Domain → Piece
  | .dotAtom a => a.piece e (Dotted.piece (AtomText.piece e))
  | .literal a => a.piece e fun i => Piece.literal [91] ++ i.piece e .dtext ++ Piece.literal [93]
  | .obsolete parts => (parts.piece (Padded.piece e (AtomText.piece e))).obs

structure AddrSpec where
  localPart : LocalPart
  domain : Domain

def AddrSpec.piece (e : Encoding) (a : AddrSpec) : Piece :=
  a.localPart.piece e ++ literal [64] ++ a.domain.piece e

/-- obs-domain-list followed by its colon. The first domain is mandatory.
Each subsequent comma has independent optional CFWS and @domain. -/
structure Route where
  leading : List (Option CFWS) -- each item is a CFWS or a comma
  first : Domain
  rest : List (Option CFWS × Option Domain)

def Route.piece (e : Encoding) (r : Route) : Piece :=
  let atDomain := fun d : Domain => literal [64] ++ d.piece e
  let before := concat (r.leading.map (fun x => x.elim (literal [44]) (CFWS.piece e)))
  (before ++ atDomain r.first ++ concat (r.rest.map fun (ws, d) =>
    literal [44] ++ optional (CFWS.piece e) ws ++ optional atDomain d) ++ literal [58]).obs.hide

structure AngleCore where
  route : Option Route
  address : AddrSpec

abbrev AngleAddr := Padded AngleCore

def anglePiece (e : Encoding) : AngleAddr → Piece :=
  Padded.piece e fun a => enclosed 60 62 (optional (Route.piece e) a.route ++ a.address.piece e)

def Leaf : Terminal → Type
  | .vchar => Octets
  | .fws => Folding
  | .cfws => CFWS
  | .word => Word
  | .dotAtomText => Dotted AtomText
  | .dtext => Content
  | .localPart => LocalPart
  | .domain => Domain
  | .addrSpec => AddrSpec
  | .angleAddr => AngleAddr

def leafPiece (e : Encoding) : (k : Terminal) → Leaf k → Piece
  | .vchar, s => ⟨s, s, character e .vchar s, false⟩
  | .fws, w => w.piece.hide
  | .cfws, w => w.piece e
  | .word, w => wordPiece e w
  | .dotAtomText, w => w.piece (AtomText.piece e)
  | .dtext, w => w.piece e .dtext
  | .localPart, w => w.piece e
  | .domain, w => w.piece e
  | .addrSpec, w => w.piece e
  | .angleAddr, w => anglePiece e w

def lexicon (e : Encoding) : Lexicon where
  modern k s v := ∃ w, (leafPiece e k w).Reads .modern s v
  extra k s v := ∃ w, (leafPiece e k w).Reads .receive s v

end Silmaril.Formats.Email.IMF.Wire

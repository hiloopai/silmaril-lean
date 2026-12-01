module

public import Silmaril.Formats.Tokenization.Defs

/-!
# Generic concrete/abstract syntax and prettyprinter relations

A format reader turns bytes into an abstract value and a prettyprinter turns an
abstract value back into bytes. This module gives the *relational vocabulary*
for that round trip, as small reusable predicates rather than one large class,
and it layers cleanly onto `Silmaril.Formats.Tokenization`, which already
denotes a token list as bytes.

Three primitive relations are kept separate:

* `Abstract CST AST` — a concrete syntax tree `c` abstracts to (parses as) an
  abstract syntax tree `a`. This is the parse/abstraction layer.
* `Yield CST Token` — a concrete syntax tree `c` yields a token sequence.
* `Tokenization.lift R : List Token → Bytes → Prop` — a token sequence denotes
  bytes (reused verbatim from the tokenization layer).

Their existential compositions give the two derived relations a reader and a
printer are specified against: `Spell` (CST → bytes), `Render` (AST → bytes) and
its flip `Recognize` (bytes → AST). Implementation predicates
(`ParserSound`/`ParserComplete`, `Compatible`, and the printer policies
`PrinterValid`/`PrinterFaithful`/`BytePreserving`/`Canonical`) specify a parser
`Bytes → Option AST` or a fixed-width printer `AST → Bytes` against those
relations. `Lowering` packages an `erase`/`embed` retraction (the named law
`erase_embed`) whose abstraction relation is the graph of `erase`.

Ambiguity is split into *concrete* ambiguity (a byte string with several CST
witnesses) and *abstract* ambiguity (several AST results); `ByteEquiv` compares
two renderings by their denoted byte sets, pointwise. This module defines no
`Doc`/Wadler algebra — the Lisp lane owns that — but every printer predicate is
stated for a plain `AST → Bytes` function, so a fixed-width printer fits.
-/

@[expose] public section

namespace Silmaril.Formats.SyntaxRel

open Silmaril.Formats.Tokenization

universe u

variable {CST AST Token : Type u}

/-! ## Primitive relations -/

/-- `Abstract c a`: the concrete syntax tree `c` abstracts to the abstract
syntax tree `a` (the parse/abstraction relation). A single `c` may abstract to
several `a` (a grammar ambiguity) or none. -/
abbrev Abstract (CST AST : Type u) := CST → AST → Prop

/-- `Yield c ts`: the concrete syntax tree `c` yields the token sequence `ts`. -/
abbrev Yield (CST Token : Type u) := CST → List Token → Prop

/-! ## Existential compositions -/

/-- Bytes spelled by a concrete syntax tree: some yielded token list denotes
them. This composes `Yield` with the reused token denotation `lift`. -/
def Spell (Y : Yield CST Token) (R : Family Token) : CST → Bytes → Prop :=
  fun c b => ∃ ts, Y c ts ∧ lift R ts b

/-- Bytes `b` render the abstract value `a`: some concrete tree abstracts to `a`
and spells `b`. The whole print path AST → CST → tokens → bytes. -/
def Render (Abs : Abstract CST AST) (Y : Yield CST Token) (R : Family Token) :
    AST → Bytes → Prop :=
  fun a b => ∃ c, Abs c a ∧ Spell Y R c b

/-- The same composition read as a parse: bytes `b` are recognized as `a`. -/
def Recognize (Abs : Abstract CST AST) (Y : Yield CST Token) (R : Family Token) :
    Bytes → AST → Prop :=
  fun b a => Render Abs Y R a b

/-! ## Implementation predicates for a parser -/

/-- Every success of an executable parser is a genuine recognition. -/
def ParserSound (Rec : Bytes → AST → Prop) (p : Bytes → Option AST) : Prop :=
  ∀ ⦃b a⦄, p b = some a → Rec b a

/-- The executable parser returns every recognition (requires unambiguity). -/
def ParserComplete (Rec : Bytes → AST → Prop) (p : Bytes → Option AST) : Prop :=
  ∀ ⦃b a⦄, Rec b a → p b = some a

/-- Parser and printer round-trip: printing then parsing returns the value. -/
def Compatible (p : Bytes → Option AST) (pr : AST → Bytes) : Prop :=
  ∀ a, p (pr a) = some a

/-! ## Prettyprinter policies

Three independent guarantees a fixed-width printer `pr : AST → Bytes` may offer,
weakest first. A printer is a function, so it is deterministic by construction;
these policies constrain *which* bytes it emits. -/

/-- Language-valid output: the printed bytes parse back to some value. -/
def PrinterValid (Rec : Bytes → AST → Prop) (pr : AST → Bytes) : Prop :=
  ∀ a, ∃ a', Rec (pr a) a'

/-- Faithful output: the printed bytes parse back to the same value. -/
def PrinterFaithful (Rec : Bytes → AST → Prop) (pr : AST → Bytes) : Prop :=
  ∀ a, Rec (pr a) a

/-- Byte preservation: the printer reproduces exactly the bytes a value renders
from. Only appropriate when the rendering relation pins the bytes down (for
instance when the AST retains its source spelling). -/
def BytePreserving (Ren : AST → Bytes → Prop) (pr : AST → Bytes) : Prop :=
  ∀ ⦃a b⦄, Ren a b → pr a = b

/-- Canonical output: values identified by `eqv` print identically, so the
printer chooses one representative spelling per class. -/
def Canonical (eqv : AST → AST → Prop) (pr : AST → Bytes) : Prop :=
  ∀ ⦃a a'⦄, eqv a a' → pr a = pr a'

/-! ## Determinacy and totality of a rendering -/

/-- Each value renders to at most one byte string (a deterministic encoding). -/
def RenderDeterministic (Ren : AST → Bytes → Prop) : Prop :=
  ∀ ⦃a b b'⦄, Ren a b → Ren a b' → b = b'

/-- Each value renders to at least one byte string. -/
def RenderTotal (Ren : AST → Bytes → Prop) : Prop :=
  ∀ a, ∃ b, Ren a b

/-! ## Ambiguity: concrete witnesses versus abstract results -/

/-- At most one concrete tree spells any byte string. -/
def CstUnambiguous (S : CST → Bytes → Prop) : Prop :=
  ∀ ⦃b c c'⦄, S c b → S c' b → c = c'

/-- A byte string with two distinct concrete-tree witnesses. -/
def CstAmbiguous (S : CST → Bytes → Prop) (b : Bytes) : Prop :=
  ∃ c c', c ≠ c' ∧ S c b ∧ S c' b

/-- At most one abstract value is recognized from any byte string. -/
def AstUnambiguous (Rec : Bytes → AST → Prop) : Prop :=
  ∀ ⦃b a a'⦄, Rec b a → Rec b a' → a = a'

/-- A byte string recognized as two distinct abstract values. -/
def AstAmbiguous (Rec : Bytes → AST → Prop) (b : Bytes) : Prop :=
  ∃ a a', a ≠ a' ∧ Rec b a ∧ Rec b a'

/-- Each concrete tree abstracts to at most one value. -/
def AbstractFunctional (Abs : Abstract CST AST) : Prop :=
  ∀ ⦃c a a'⦄, Abs c a → Abs c a' → a = a'

/-! ## Byte equivalence -/

/-- Two renderings denote the same set of bytes for every value, pointwise. -/
def ByteEquiv (Ren Ren' : AST → Bytes → Prop) : Prop :=
  ∀ a b, Ren a b ↔ Ren' a b

/-- Two values share a denoted byte string under one rendering. -/
def ShareBytes (Ren : AST → Bytes → Prop) (a a' : AST) : Prop :=
  ∃ b, Ren a b ∧ Ren a' b

/-! ## Erase / lower graph -/

/-- A lowering: a concrete-syntax section `embed` and an `erase` abstraction
retracting it. `erase_embed` is the retraction law — embedding then erasing is
the identity, so `embed` chooses a canonical concrete tree per abstract value. -/
structure Lowering (CST AST : Type u) where
  /-- Abstraction: erase concrete syntax (trivia, grouping) to an abstract value. -/
  erase : CST → AST
  /-- A canonical concrete tree for each abstract value. -/
  embed : AST → CST
  /-- The named retraction law. -/
  erase_embed : ∀ a, erase (embed a) = a

/-- The abstraction relation of a lowering is the graph of `erase`. -/
def Lowering.graph (L : Lowering CST AST) : Abstract CST AST :=
  fun c a => L.erase c = a

end Silmaril.Formats.SyntaxRel

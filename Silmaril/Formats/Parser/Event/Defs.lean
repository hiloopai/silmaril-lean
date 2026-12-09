module

/-!
# Structural event streams

A codec emits events in document order and folds a **complete** event list to
at most one AST. Neither operation consumes source text or lexical tokens.
The support and well-formedness predicates come from the format profile.
-/

@[expose] public section

namespace Silmaril.Formats.Parser.Event

universe u v

/-- The two executable functions. Laws are separate so a decoder may normalize
spellings or support only part of the AST type. -/
structure Codec (E : Type u) (A : Type v) where
  emit : A → List E
  decode : List E → Option A

namespace Codec

variable {E : Type u} {A : Type v} (c : Codec E A)

/-- Successful complete folds, including any accepted noncanonical streams. -/
def Accepted (es : List E) : Prop := ∃ a, c.decode es = some a

/-- Image of the emitter on supported ASTs. -/
def Canonical (P : A → Prop) (es : List E) : Prop := ∃ a, P a ∧ c.emit a = es

/-- Every supported AST survives emission and reconstruction. -/
def RoundTrips (P : A → Prop) : Prop := ∀ a, P a → c.decode (c.emit a) = some a

/-- Every reconstructed AST is supported. -/
def Sound (P : A → Prop) : Prop := ∀ es a, c.decode es = some a → P a

/-- Accepted lists match an independently specified structural language. -/
def Recognizes (wellFormed : List E → Prop) : Prop :=
  ∀ es, c.Accepted es ↔ wellFormed es

/-- Every successful fold reproduces the original event list on re-emission. -/
def Strict : Prop := ∀ es a, c.decode es = some a → c.emit a = es

/-- Re-emit a successful fold. Rejection stays rejection. -/
def normalize? (es : List E) : Option (List E) := (c.decode es).map c.emit

end Codec
end Silmaril.Formats.Parser.Event

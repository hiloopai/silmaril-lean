module

public import Silmaril.Calculi.Forth.Maps.Thms

/-!
# Raw, atom-and-symbol and explicit word languages

All three use `Machine`. Decoding is done before dispatch. In a named
language only the dictionary implementation has access to primitive indices.
-/

@[expose] public section

namespace Silmaril.Calculi.Forth

open CategoryTheory

/-- Arbitrary token type with a total decoder. It may have aliases or omit instructions. -/
structure RawLanguage where
  model : Presentation
  Token : Type
  decode : Token → model.sig.Word

namespace RawLanguage

def lower (X : RawLanguage) (ws : List X.Token) : List X.model.sig.Word :=
  ws.map X.decode

def run (X : RawLanguage) (n : Nat) (ws : List X.Token) (s : List X.model.sig.Atom) :
    Option (Outcome X.model.sig.Atom) :=
  X.model.machine.run n ⟨X.lower ws, s, []⟩

/-- Construct a language whose dictionary bodies also use the raw token type. -/
def ofDictionary (X : Alphabet) (W : Type) (decode : W → X.Word)
    (dict : X.Name → Option (List W)) (prim : X.Op → List X.Atom → Outcome X.Atom)
    (test : X.Atom → Bool) : RawLanguage where
  model := ⟨X, ⟨fun n => (dict n).map (List.map decode), prim, test⟩⟩
  Token := W
  decode := decode

structure Hom (X Y : RawLanguage) where
  model : X.model ⟶ Y.model
  token : X.Token → Y.Token
  comm : ∀ t, Y.decode (token t) = Alphabet.mapWord model.map (X.decode t)

instance : Category RawLanguage where
  Hom := Hom
  id X := ⟨𝟙 X.model, id, fun t => (Alphabet.mapWord_id (X.decode t)).symm⟩
  comp f g := ⟨f.model ≫ g.model, g.token ∘ f.token, fun t => by
    exact (g.comm _).trans ((congrArg _ (f.comm t)).trans (Alphabet.mapWord_comp _ _ _).symm)⟩

/-- The fully explicit model into which tokens decode. -/
def expose : RawLanguage ⥤ Presentation where
  obj := model
  map f := f.model

end RawLanguage

/-- Use the full word type as tokens and identity as decoder. -/
def Presentation.raw : Presentation ⥤ RawLanguage where
  obj X := ⟨X, X.sig.Word, id⟩
  map f := ⟨f, Alphabet.mapWord f.map, fun _ => rfl⟩
  map_id X := by congr 1; exact funext Alphabet.mapWord_id
  map_comp f g := by congr 1; exact funext (Alphabet.mapWord_comp f.map g.map)

/-- Public syntax has exactly two alternatives. -/
abbrev NamedWord (X : Alphabet) := X.Atom ⊕ X.Name

namespace NamedWord

def lower {X : Alphabet} : NamedWord X → X.Word
  | .inl a => .lit a
  | .inr n => .call n

def map {X Y : Alphabet} (f : X ⟶ Y) : NamedWord X → NamedWord Y :=
  Sum.map f.atom f.name

end NamedWord

/-- An ordinary definition is again written using only atoms and symbols.
The other two cases are native dictionary entries hidden behind a call. -/
inductive Binding (X : Alphabet) where
  | body (ws : List (NamedWord X))
  | primitive (p : X.Op)
  | choice (yes no : X.Name)

def Binding.lower {X : Alphabet} : Binding X → List X.Word
  | .body ws => ws.map NamedWord.lower
  | .primitive p => [.prim p]
  | .choice y n => [.branch y n]

structure NamedLanguage where
  sig : Alphabet
  table : sig.Name → Option (Binding sig)
  prim : sig.Op → List sig.Atom → Outcome sig.Atom
  test : sig.Atom → Bool

namespace NamedLanguage

def model (X : NamedLanguage) : Presentation :=
  ⟨X.sig, ⟨fun n => (X.table n).map Binding.lower, X.prim, X.test⟩⟩

/-- Arrows are strict maps of the expanded dictionaries. -/
instance : Category NamedLanguage where
  Hom X Y := X.model ⟶ Y.model
  id X := 𝟙 X.model
  comp f g := f ≫ g
  id_comp f := Category.id_comp (obj := Presentation) f
  comp_id f := Category.comp_id (obj := Presentation) f
  assoc f g h := Category.assoc (obj := Presentation) f g h

def expose : NamedLanguage ⥤ Presentation where
  obj := model
  map f := f

def raw : NamedLanguage ⥤ RawLanguage where
  obj X := ⟨X.model, NamedWord X.sig, NamedWord.lower⟩
  map f := ⟨f, NamedWord.map f.map, fun t => by cases t <;> rfl⟩
  map_id X := by congr 1; funext w; cases w <;> rfl
  map_comp f g := by congr 1; funext w; cases w <;> rfl

def run (X : NamedLanguage) (n : Nat) (ws : List (NamedWord X.sig)) (s : List X.sig.Atom) :
    Option (Outcome X.sig.Atom) :=
  (raw.obj X).run n ws s

end NamedLanguage

namespace Presentation

/-- Disjoint names prevent capture of either original or generated entries. -/
inductive Address (N P : Type) where
  | original (name : N)
  | builtin (op : P)
  | select (yes no : N)
  deriving DecidableEq, Repr

def namedSig (X : Alphabet) : Alphabet := ⟨X.Atom, Address X.Name X.Op, X.Op⟩

def nameWord {X : Alphabet} : X.Word → NamedWord (namedSig X)
  | .lit a => .inl a
  | .call n => .inr (.original n)
  | .prim p => .inr (.builtin p)
  | .branch y n => .inr (.select y n)

def nameCode {X : Alphabet} (ws : List X.Word) := ws.map nameWord

/-- Original entries keep their code structure, including recursive references.
Native entries are invoked through generated symbols. -/
def named (X : Presentation) : NamedLanguage where
  sig := namedSig X.sig
  table
    | .original n => (X.machine.dict n).map (fun ws => .body (nameCode ws))
    | .builtin p => some (.primitive p)
    | .select y n => some (.choice (.original y) (.original n))
  prim := X.machine.applyPrim
  test := X.machine.test

def nameMap {X Y : Alphabet} (f : X ⟶ Y) : namedSig X ⟶ namedSig Y where
  atom := f.atom
  opcode := f.opcode
  name
    | .original n => .original (f.name n)
    | .builtin p => .builtin (f.opcode p)
    | .select y n => .select (f.name y) (f.name n)

end Presentation
end Silmaril.Calculi.Forth

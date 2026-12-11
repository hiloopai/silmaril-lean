module

public import Silmaril.Calculi.Forth.Defs
public import Mathlib.CategoryTheory.Types.Basic

/-! # Maps of word alphabets and their interpretations -/

@[expose] public section

namespace Silmaril.Calculi.Forth

open CategoryTheory

structure Alphabet where
  Atom : Type
  Name : Type
  Op : Type

namespace Alphabet

structure Hom (X Y : Alphabet) where
  atom : X.Atom → Y.Atom
  name : X.Name → Y.Name
  opcode : X.Op → Y.Op

instance : Category Alphabet where
  Hom := Hom
  id _ := ⟨id, id, id⟩
  comp f g := ⟨g.atom ∘ f.atom, g.name ∘ f.name, g.opcode ∘ f.opcode⟩

variable {X Y Z : Alphabet}

abbrev Word (X : Alphabet) := Forth.Word X.Atom X.Name X.Op

def mapWord (f : X ⟶ Y) : X.Word → Y.Word
  | .lit a => .lit (f.atom a)
  | .call n => .call (f.name n)
  | .prim p => .prim (f.opcode p)
  | .branch y n => .branch (f.name y) (f.name n)

def mapCode (f : X ⟶ Y) : List X.Word → List Y.Word := List.map (mapWord f)

@[simp] theorem mapWord_id (w : X.Word) : mapWord (𝟙 X) w = w := by cases w <;> rfl

@[simp] theorem mapWord_comp (f : X ⟶ Y) (g : Y ⟶ Z) (w : X.Word) :
    mapWord (f ≫ g) w = mapWord g (mapWord f w) := by cases w <;> rfl

@[simp] theorem mapCode_id (ws : List X.Word) : mapCode (𝟙 X) ws = ws := by
  simp [mapCode, show mapWord (𝟙 X) = id from funext mapWord_id]

@[simp] theorem mapCode_comp (f : X ⟶ Y) (g : Y ⟶ Z) (ws : List X.Word) :
    mapCode (f ≫ g) ws = mapCode g (mapCode f ws) := by
  simp [mapCode, show mapWord (f ≫ g) = mapWord g ∘ mapWord f from funext (mapWord_comp f g)]

theorem mapCode_append (f : X ⟶ Y) (a b : List X.Word) :
    mapCode f (a ++ b) = mapCode f a ++ mapCode f b :=
  List.map_append

/-- The functor of finite word sequences. Its arrows preserve concatenation. -/
def programs : Alphabet ⥤ Type where
  obj X := List X.Word
  map f := ↾(mapCode f)
  map_id X := by ext ws : 3; exact mapCode_id ws
  map_comp f g := by ext ws : 3; exact mapCode_comp f g ws

def mapState (f : X ⟶ Y) (c : State X.Atom X.Name X.Op) : State Y.Atom Y.Name Y.Op :=
  ⟨mapCode f c.code, c.stack.map f.atom, c.kont.map (mapCode f)⟩

def mapOutcome (f : X ⟶ Y) : Outcome X.Atom → Outcome Y.Atom :=
  Except.map (List.map f.atom)

def mapMove (f : X ⟶ Y) : Move X.Atom X.Name X.Op → Move Y.Atom Y.Name Y.Op
  | .more c => .more (mapState f c)
  | .halt r => .halt (mapOutcome f r)

end Alphabet

/-- An alphabet with a chosen interpretation of calls, primitives and flags. -/
structure Presentation where
  sig : Alphabet
  machine : Machine sig.Atom sig.Name sig.Op

namespace Presentation

open Alphabet

/-- Strict homomorphisms commute with lookup (including misses), primitive
execution (including faults) and flag testing. No injectivity is required. -/
structure Hom (X Y : Presentation) where
  map : X.sig ⟶ Y.sig
  dict : ∀ n, Y.machine.dict (map.name n) = (X.machine.dict n).map (mapCode map)
  prim : ∀ p s, Y.machine.applyPrim (map.opcode p) (s.map map.atom) =
    mapOutcome map (X.machine.applyPrim p s)
  test : ∀ a, Y.machine.test (map.atom a) = X.machine.test a

end Presentation
end Silmaril.Calculi.Forth

module

import Silmaril.Formats.Dasl.Object.Codec.Thms

/-! Checked examples for the object codecs: supported and unsupported constructors,
round trips, and transport of an object format with an injection on names. -/

namespace Silmaril.Formats.Dasl.NamedObject.CodecExamples

open CategoryTheory Silmaril.Formats.Parser Silmaril.Formats.Transport

/-- `Fin 2 ↪ Fin 3`, keeping each name. -/
def widen : Fin 2 ↪ Fin 3 := Fin.castSuccEmb

/-- Supported constructors decode; their encoding is the tree itself. -/
example : (codec (Fin 2)).decode (.blob 1 .empty) = some (.blob 1 .empty) := rfl

example : (codec (Fin 2)).encode (.obj 0 .null) = some (Tree.obj 0 .null) := rfl

/-- Unsupported constructors are outside the codec. -/
example : (codec (Fin 2)).decode .null = none := rfl

example : ¬ (codec (Fin 2)).Dom (.list 0 Fin.elim0) := by
  rw [codec_dom_iff]; nofun

/-- Unnamed values: the same view. -/
example : ValueObject.codec.decode (Value.obj .null) = some (.obj .null) := rfl

/-- The format that reads only the kind of an object. -/
def isObj {Name : Type} : NamedObject Name → Bool
  | .obj _ _ => true
  | .blob _ _ => false

abbrev kindFormat (Name : Type) : ParserFormat := ⟨Name, Bool, ParseAST.graph isObj⟩

def kindHom {Name Next : Type} (names : Name ↪ Next) : kindFormat Name ⟶ kindFormat Next :=
  ⟨names, id, fun s _ h => by cases s <;> exact h⟩

/-- On the general carrier, the transported kind format reads an object root. -/
example : (ParserFormat.transport.obj (kindFormat (Fin 2))).rel (Tree.obj 0 .null) true :=
  ⟨.obj 0 .null, rfl, rfl⟩

/-- and nothing else. -/
example : ¬ (ParserFormat.transport.obj (kindFormat (Fin 2))).rel Tree.null true := by
  rintro ⟨_, h, _⟩; cases h

/-- The injection acts on the general carrier by renaming. -/
example : (ParserFormat.transport.map (kindHom widen)).carrier (Tree.obj 1 .null) = Tree.obj 1 .null := rfl

/-- Its generated PER is the direct pullback, and it is preserved along the injection. -/
example : ParseAST.per (ParserFormat.transport.obj (kindFormat (Fin 3))).rel
    (Named.rename widen (Tree.obj (0 : Fin 2) .null)) (Named.rename widen (Tree.obj (1 : Fin 2) (.bool true))) := by
  exact ParseAST.Hom.per_map (ParserFormat.transport.map (kindHom widen))
    (s := Tree.obj (0 : Fin 2) .null) (t := Tree.obj 1 (.bool true)) <| .single ⟨true, ⟨.obj 0 .null, rfl, rfl⟩, ⟨.obj 1 (.bool true), rfl, rfl⟩⟩

/-- Pulled back along the codec, `exact` observes names and `erased` does not. -/
example : ¬ ((codec (Fin 2)).pullPER (exact (Fin 2)).toPER).rel (Tree.obj 0 .null) (Tree.obj 1 .null) := by
  rw [pullPER_exact_rel]; rintro ⟨h, -⟩; cases h

example : ((codec (Fin 2)).pullPER (erased (Fin 2)).toPER).rel (Tree.obj 0 .null) (Tree.obj 1 .null) :=
  pullPER_erased_rel.mpr ⟨.obj _ _, .obj _ _, rfl⟩

end Silmaril.Formats.Dasl.NamedObject.CodecExamples

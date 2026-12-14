module

public import Silmaril.Calculi.Forth.Embedding.Defs
public import Silmaril.Calculi.Forth.Institution.Defs
public import Silmaril.Calculi.ForspCategory.Alphabet.Thms

/-! # The compiled instruction stream and its alphabet -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge
open CategoryTheory
open Embedding (Symbol Op)
open ForspCategory (Program)

variable {A N P : Type}

/-- The spine of one emitted instruction. Branch blocks remain nested objects. -/
def instruction : Word A N P → Program (.quote : Symbol N) A (Op P)
  | .lit a => ⟨[.data a], .word (by simp) .nil⟩
  | .call n => ⟨[.sym (.name n), .sym .enter], .word (by simp) (.word (by simp) .nil)⟩
  | .prim p => ⟨[.prim (.user p), .sym .force], .word (by simp) (.word (by simp) .nil)⟩
  | .branch y n => ⟨[Embedding.call y .nil, Embedding.call n .nil, .sym .choose],
      .word (by simp [Embedding.call]) (.word (by simp [Embedding.call]) (.word (by simp) .nil))⟩

def program (ws : Code A N P) : Program (.quote : Symbol N) A (Op P) :=
  ws.foldr (fun w p => (instruction w).seq p) .skip

abbrev signature (X : Alphabet) : ForspCategory.Signature :=
  ⟨Symbol X.Name, X.Atom, Op X.Op, .quote⟩

/-- Forsp renamings reflect symbol equality. Restrict only dictionary
names. Atom and primitive maps can still identify elements. -/
structure Vocabulary where
  alphabet : Alphabet

instance : Category Vocabulary where
  Hom X Y := {σ : X.alphabet ⟶ Y.alphabet // Function.Injective σ.name}
  id X := ⟨𝟙 X.alphabet, fun _ _ e => e⟩
  comp σ τ := ⟨σ.1 ≫ τ.1, τ.2.comp σ.2⟩

def alphabets : Vocabulary ⥤ Alphabet where
  obj := Vocabulary.alphabet
  map σ := σ.val

def symbols {M : Type} (f : N → M) : Symbol N → Symbol M
  | .quote => .quote | .enter => .enter | .force => .force | .choose => .choose
  | .name n => .name (f n)

def ops {Q : Type} (f : P → Q) : Op P → Op Q
  | .enter => .enter | .force => .force | .choose => .choose | .user p => .user (f p)

variable {X Y : Alphabet}

def liftNames (σ : X ⟶ Y) (hi : Function.Injective σ.name) : signature X ⟶ signature Y :=
  ⟨⟨symbols σ.name, σ.atom, ops σ.opcode, id⟩, by
    change Function.Injective (symbols σ.name)
    rintro x y h
    cases x <;> cases y <;> simp_all [symbols, hi.eq_iff], rfl⟩

end Silmaril.Calculi.Forth.ForspBridge

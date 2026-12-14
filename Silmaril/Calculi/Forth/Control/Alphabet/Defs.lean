module

public import Silmaril.Calculi.Forth.Control.Defs
public import Silmaril.Calculi.Forth.Maps.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms

/-! # Renaming opcodes inside compiled Forth dictionary entries -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control

open CategoryTheory

abbrev signature (α Φ : Type) : Alphabet := ⟨Cell α, Name α Φ, Prim Φ⟩

variable {α Φ Ψ : Type} (f : Φ → Ψ)

def mapPrim : Prim Φ → Prim Ψ
  | .stack p => .stack p
  | .invoke i => .invoke (f i)

mutual
  def mapName : Name α Φ → Name α Ψ
    | .block p => .block (mapBody p)
    | .loop n p => .loop n (mapBody p)

  def mapBody : Program α Φ → Program α Ψ
    | [] => []
    | w :: ws => mapWord w :: mapBody ws

  def mapWord : (signature α Φ).Word → (signature α Ψ).Word
    | .lit x => .lit x
    | .prim p => .prim (mapPrim f p)
    | .call n => .call (mapName n)
    | .branch a b => .branch (mapName a) (mapName b)
end

def alphabetMap (α : Type) (f : Φ → Ψ) : signature α Φ ⟶ signature α Ψ :=
  ⟨id, mapName f, mapPrim f⟩

end Silmaril.Calculi.Forth.Control

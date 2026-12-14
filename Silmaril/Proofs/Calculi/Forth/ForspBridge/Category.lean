module

public import Silmaril.Calculi.Forth.ForspBridge.Category.Defs

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Proofs
open CategoryTheory
open Embedding (encode)
open ForspCategory (Program)

variable {A N P : Type} {X Y Z : Alphabet}

theorem bodyEq (ws : Code A N P) : (program ws).body = encode ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ((instruction w).seq (program ws)).body = Embedding.emit w (encode ws)
    rw [← ih]
    cases w <;> rfl

theorem programAppend (ws vs : Code A N P) :
    program (ws ++ vs) = (program ws).seq (program vs) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (instruction w).seq (program (ws ++ vs)) =
      ((instruction w).seq (program ws)).seq (program vs)
    rw [ih, Program.seq_assoc]

private theorem namesExt {U V : ForspCategory.Signature} {f g : U ⟶ V}
    (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

theorem namesId (X : Alphabet) (h) : liftNames (𝟙 X) h = 𝟙 (signature X) := by
  apply namesExt
  change Forsp.Map.mk (symbols id) id (ops id) id = Forsp.Map.mk id id id id
  congr 1 <;> funext x <;> cases x <;> rfl

theorem namesComp (f : X ⟶ Y) (g : Y ⟶ Z) (hf) (hg) (hfg) :
    liftNames (f ≫ g) hfg = liftNames f hf ≫ liftNames g hg := by
  apply namesExt
  change Forsp.Map.mk (symbols (g.name ∘ f.name)) _ (ops (g.opcode ∘ f.opcode)) _ =
    Forsp.Map.mk (symbols g.name ∘ symbols f.name) _ (ops g.opcode ∘ ops f.opcode) _
  congr 1 <;> funext x <;> cases x <;> rfl

theorem programMap (σ : X ⟶ Y) (hi : Function.Injective σ.name) (ws : List X.Word) :
    ForspCategory.rename (liftNames σ hi) (program ws) = program (Alphabet.mapCode σ ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ForspCategory.rename (liftNames σ hi) ((instruction w).seq (program ws)) =
      (instruction (Alphabet.mapWord σ w)).seq (program (Alphabet.mapCode σ ws))
    rw [ForspCategory.rename_seq, ih]
    congr 1
    apply Subtype.ext
    cases w <;> simp [ForspCategory.rename, liftNames, instruction, Alphabet.mapWord,
      Forsp.Map.obj, symbols, ops, Embedding.call]

end Silmaril.Calculi.Forth.ForspBridge.Proofs

module

public import Silmaril.Calculi.Forth.ForspBridge.Category.Defs
public import Silmaril.Calculi.Forth.Embedding.Thms
import Silmaril.Proofs.Calculi.Forth.ForspBridge.Category

/-! # A faithful functor on syntax, natural in the vocabulary -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge
open CategoryTheory

variable {A N P : Type} {X Y : Alphabet}

@[simp] theorem program_body (ws : Code A N P) : (program ws).body = Embedding.encode ws :=
  Proofs.bodyEq ws

theorem program_append (ws vs : Code A N P) :
    program (ws ++ vs) = (program ws).seq (program vs) :=
  Proofs.programAppend ws vs

theorem program_injective : Function.Injective (program (A := A) (N := N) (P := P)) :=
  fun _ _ h => Embedding.encode_injective (by rw [← program_body, ← program_body, h])

/-- Each word list is sent to its exact compiled code. -/
def compiler (X : Alphabet) : Institution.Programs X ⥤ (signature X).programs :=
  Institution.interpret X .store (fun ws => (program ws).arrow) rfl program_append

instance (X : Alphabet) : (compiler X).Faithful where
  map_injective h := program_injective (A := X.Atom) (N := X.Name) (P := X.Op) h

theorem liftNames_id (X : Alphabet) (h) : liftNames (𝟙 X) h = 𝟙 (signature X) :=
  Proofs.namesId X h

theorem liftNames_comp {Z : Alphabet} (σ : X ⟶ Y) (τ : Y ⟶ Z) (hs) (ht) (hst) :
    liftNames (σ ≫ τ) hst = liftNames σ hs ≫ liftNames τ ht :=
  Proofs.namesComp σ τ hs ht hst

def signatures : Vocabulary ⥤ ForspCategory.Signature where
  obj X := signature X.alphabet
  map σ := liftNames σ.val σ.property
  map_id X := liftNames_id X.alphabet _
  map_comp σ τ := liftNames_comp σ.val τ.val _ _ _

theorem rename_program (σ : X ⟶ Y) (hi : Function.Injective σ.name) (ws : List X.Word) :
    ForspCategory.rename (liftNames σ hi) (program ws) = program (Alphabet.mapCode σ ws) :=
  Proofs.programMap σ hi ws

theorem compiler_natural (σ : X ⟶ Y) (hi : Function.Injective σ.name) :
    compiler X ⋙ ForspCategory.renamingFunctor (liftNames σ hi) =
      Institution.rename σ ⋙ compiler Y :=
  Functor.hext (fun _ => rfl) (fun _ _ ws => heq_of_eq (rename_program σ hi ws))

end Silmaril.Calculi.Forth.ForspBridge

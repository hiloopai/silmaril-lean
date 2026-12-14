module

public import Silmaril.Calculi.Forth.Control.Alphabet.Defs
import Silmaril.Proofs.Calculi.Forth.Control.Alphabet

/-! # Naturality of the Forth compiler on public instruction alphabets -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control

open CategoryTheory
open Silmaril.Isotope.LambdaSSA (Region)

variable {α Φ Ψ Ω : Type} {m : Nat}

theorem alphabetMap_id (α Φ : Type) : alphabetMap α (id : Φ → Φ) = 𝟙 _ :=
  Proofs.alphabetMap_id

theorem alphabetMap_comp (α : Type) (f : Φ → Ψ) (g : Ψ → Ω) :
    alphabetMap α (g ∘ f) = alphabetMap α f ≫ alphabetMap α g :=
  Proofs.alphabetMap_comp f g

def alphabets (α : Type) : Type ⥤ Alphabet where
  obj := signature α
  map f := alphabetMap α f
  map_id Φ := alphabetMap_id α Φ
  map_comp f g := alphabetMap_comp α f g

theorem rename_entry (f : Φ → Ψ) (r : Region Φ) :
    Alphabet.mapCode (alphabetMap α f) (entry r) = entry (r.mapInstr f) :=
  Proofs.rename_entry f r

theorem rename_compile (f : Φ → Ψ) (a : Fin m → Region Φ) :
    Alphabet.mapCode (alphabetMap α f) (compile a) = compile (fun i => (a i).mapInstr f) :=
  Proofs.rename_compile f a

end Silmaril.Calculi.Forth.Control

module

public import Silmaril.SSA.Krishnaswami.Complete.EncDec.Thms
public import Silmaril.SSA.CalculusInstitution.KleisliImageModels
public import Silmaril.SSA.NativeEquations.Words.Defs
public import Silmaril.SSA.SequentialFoundations.Separation.Defs

/-!
# The Kleisli image at the syntactic value category

Neel Krishnaswami, *ssa-v2*, `notes/proofs.md` §§9.3–9.5.
See `NOTICES/KrishnaswamiSSA` for attribution and the pinned revision.
These Silmaril definitions specialize the model inclusion to his term model.
-/

@[expose] public section

namespace SSA.TermModelImage

open CategoryTheory MonoidalCategory
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

/-- Fix both the value category of pure terms and the interpretation of each symbol. -/
def model (S : Sig) : Categorical (Syn S) S := ⟨Syn.K S, Syn.interp S⟩

/-- Some strong Elgot monad model on this same base and signature maps to a
model isomorphic to the term model, including iteration and the primitive assignments. -/
def InImage (S : Sig) : Prop := (embed (Syn S) S).essImage (model S)

/-- No base sorts or pure instructions. The only effectful instruction has type 1 → 1. -/
abbrev tickSig : Sig := NativeEquations.Words.sig Empty Unit

/-- Run the instruction n times and return unit, ignoring the unit input. -/
def ticks (n : Nat) : (Syn.K tickSig).Hom (𝟙_ (Syn tickSig)) (𝟙_ (Syn tickSig)) :=
  Syn.kmk (NativeEquations.Words.source (Γ := []) (List.replicate n (.inr ())) false).wk

end SSA.TermModelImage

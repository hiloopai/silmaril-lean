module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Categorical.Realization.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter

/-! # Flat CFG code is LetIter code, on the original typed arrows

`Body.iterD_denotes`: the code of a flat block or entry (exact LetCase
operands under `let`, `let₂` and `case`, ending in jumps to internal blocks
or ordered exits) has, as a structural λSSA region (`RegionDenotes`), the
arrow `contextMap ≫ denote (Body.iterD b) ≫ decodeAll`: its compiled LetIter
code, after the context comparison, with the packed jump decoded back into
the original label coproduct. Jumps keep their actual labels and payloads;
internal and outward jumps are distinguished only by the decoder.

Assumptions: a strong Elgot Freyd model and an instruction model. No
coherence class is needed for the witness. `Body.denoteRegion_iterD` is the
same statement for the chosen `denoteRegion`, under `RegionTypingCoherent`.

This covers the code of each block. Assembling a whole cyclic flat graph
(`.cfg`) into one LetIter loop with captured variables is a further step.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory CategoryTheory.Limits
open SSA.FiniteSum (append)
open LambdaSSA.Semantics.Categorical (RegionDenotes RegionTypingCoherent denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe u v w h k

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ] {blocks exits : Nat}
  {R : Fin blocks → τ} {D : Fin exits → τ}

theorem Body.toHasType {m : Nat} {γ : BoundCtx τ m} {f : Flat Φ (blocks + exits) m}
    (b : Body Φ (append R D) γ f) : Flat.HasType (append R D) γ f :=
  Body.toHasType_proof b

variable {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

theorem Body.iterD_denotes {m : Nat} {γ : BoundCtx τ m} {f : Flat Φ (blocks + exits) m}
    (b : Body Φ (append R D) γ f) :
    RegionDenotes J M b.toHasType.erase
      (J.map (contextMap M γ) ≫ LetIter.Semantics.Categorical.denote J M b.iterD ≫
        J.map (decodeAll M R D)) :=
  Body.iterD_denotes_proof J M b

theorem Body.denoteRegion_iterD [RegionTypingCoherent (Φ := Φ) J M] {m : Nat} {γ : BoundCtx τ m}
    {f : Flat Φ (blocks + exits) m} (b : Body Φ (append R D) γ f) :
    denoteRegion J M b.toHasType.erase =
      J.map (contextMap M γ) ≫ LetIter.Semantics.Categorical.denote J M b.iterD ≫
        J.map (decodeAll M R D) :=
  ((b.iterD_denotes J M).eq_denote J M).symm

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

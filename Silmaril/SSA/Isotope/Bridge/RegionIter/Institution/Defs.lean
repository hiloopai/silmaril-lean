module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Institution.Functor.Defs
public import Silmaril.Raw.SSA.Isotope.LambdaSSA.InstructionMap
public import Silmaril.Raw.SSA.Isotope.Morphism.Instructions.LetIter
public import Silmaril.SSA.Isotope.LetIter.Categorical.Coherence.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Defs

/-! # Full native region equations and compiled LetIter equations as rooms

Over the existing primitive signature category `InstrSig τ ε` and the existing
discrete categories of coherent categorical models (`coherentModelCategory`,
with the existing reduct `reductFunctor`):

- `regionRoom J P`: sentences are equations between two exactly typed native
  λSSA regions (full syntax, nested CFGs included) at a bound context and an
  ordered exit family; a coherent model satisfies one when the chosen
  `denoteRegion` arrows agree. `mapRegionEquation` relabels instructions.
- `iterRoom J P`: sentences are equations between two exactly typed LetIter
  terms over the empty free context; models are coherent models whose LetIter
  denotation is typing-coherent (`IterModel`); a model satisfies an equation
  when every pair of derivations has equal denotations.
- `Derivation.relabel g`: instruction relabelling of LetIter derivations
  along a signature map, transporting at primitives.
-/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Room)
open Silmaril.Isotope.Theory (TypingIndex)
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer, HasType → IHasType

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- A bound context together with an ordered exit family. -/
structure NativeIndex (τ : Type) where
  vars : Nat
  ctx : BoundCtx τ vars
  labels : Nat
  exits : Fin labels → τ

/-- An exactly typed native region at a native index. -/
abbrev RegionSide (P : InstrSig τ ε) (i : NativeIndex τ) :=
  { r : LambdaSSA.Region P.Instr // LambdaSSA.Region.HasType i.ctx.toList r (List.ofFn i.exits) }

/-- An equation between two exactly typed native regions. -/
abbrev RegionEquation (P : InstrSig τ ε) := Σ i : NativeIndex τ, RegionSide P i × RegionSide P i

/-- Relabel the instructions of a typed native region. -/
def mapRegionSide (g : P ⟶ Q) {i : NativeIndex τ} (s : RegionSide P i) : RegionSide Q i :=
  ⟨s.1.mapInstr g.instr, s.2.mapInstr g.instr ⟨g.source, g.target⟩⟩

/-- Relabel both sides of a native region equation. -/
def mapRegionEquation (g : P ⟶ Q) (e : RegionEquation P) : RegionEquation Q :=
  ⟨e.1, mapRegionSide g e.2.1, mapRegionSide g e.2.2⟩

/-- An exactly typed LetIter term over the empty free context. -/
abbrev IterSide (P : InstrSig τ ε) (i : TypingIndex τ) :=
  { a : ITm Empty P.Instr i.depth // IHasType P.Instr Γ₀ i.bound a i.result }

/-- An equation between two exactly typed LetIter terms. -/
abbrev IterEquation (P : InstrSig τ ε) := Σ i : TypingIndex τ, IterSide P i × IterSide P i

/-- Change the result type of a derivation along an equality. -/
def castResult {Φ : Type} [HasTy Φ τ] {Γ : Ctx Empty τ} {n : Nat} {β : BoundCtx τ n}
    {a : ITm Empty Φ n} {A B : τ} (e : A = B) (d : IDer Φ Γ β a A) : IDer Φ Γ β a B := e ▸ d

/-- Relabel the instructions of a LetIter derivation along a signature map. -/
def relabel (g : P ⟶ Q) {Γ : Ctx Empty τ} : {n : Nat} → {β : BoundCtx τ n} → {a : ITm Empty P.Instr n} →
    {A : τ} → IDer P.Instr Γ β a A → IDer Q.Instr Γ β (a.mapInstr g.instr) A
  | _, _, _, _, .fv h => .fv h
  | _, _, _, _, .bv => .bv
  | _, _, _, _, .op (f := f) ha => castResult (g.target f) (.op (castResult (g.source f).symm (relabel g ha)))
  | _, _, _, _, .let₁ ha hb => .let₁ (relabel g ha) (relabel g hb)
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .pair ha hb => .pair (relabel g ha) (relabel g hb)
  | _, _, _, _, .let₂ ha hc => .let₂ (relabel g ha) (relabel g hc)
  | _, _, _, _, .inl ha => .inl (relabel g ha)
  | _, _, _, _, .inr hb => .inr (relabel g hb)
  | _, _, _, _, .case he hl hr => .case (relabel g he) (relabel g hl) (relabel g hr)
  | _, _, _, _, .abort ha => .abort (relabel g ha)
  | _, _, _, _, .iter ha hb => .iter (relabel g ha) (relabel g hb)

/-- Relabel a typed LetIter term. -/
def mapIterSide (g : P ⟶ Q) {i : TypingIndex τ} (s : IterSide P i) : IterSide Q i :=
  ⟨s.1.mapInstr g.instr, (LetIter.LocallyNameless.Derivation.ofHasType s.2).elim fun d => (relabel g d).toHasType⟩

/-- Relabel both sides of a LetIter equation. -/
def mapIterEquation (g : P ⟶ Q) (e : IterEquation P) : IterEquation Q :=
  ⟨e.1, mapIterSide g e.2.1, mapIterSide g e.2.2⟩

/-- Exact typing at a native index bounds the region's labels and variables. -/
theorem RegionSide.scoped {i : NativeIndex τ} (s : RegionSide P i) : s.1.Scoped i.labels i.vars := by
  simpa only [List.length_ofFn, BoundCtx.length_toList] using s.2.scoped

/-- Compile both sides of a native region equation with `SSAIter.encodeRegion`,
at the heterogeneous sum of the exits. -/
def encodeEquation (e : RegionEquation P) : IterEquation P :=
  ⟨⟨e.1.vars, e.1.ctx, SSA.FiniteSum.sumTy e.1.exits⟩,
    ⟨Morphism.SSAIter.encodeRegion e.2.1.1 e.2.1.scoped,
      Morphism.SSAIter.encodeRegion_hasType e.2.1.scoped e.2.1.2⟩,
    ⟨Morphism.SSAIter.encodeRegion e.2.2.1 e.2.2.scoped,
      Morphism.SSAIter.encodeRegion_hasType e.2.2.scoped e.2.2.2⟩⟩

section Rooms

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]

/-- Native region equations in coherent region models. -/
noncomputable def regionRoom (P : InstrSig τ ε) : Room.{0, 0, 1} where
  Sen := RegionEquation P
  Mod := coherentModelCategory J P
  Sat K e :=
    let model := (ShrinkHoms.fromShrinkHoms K).as
    (letI := model.instructions; denoteRegion J model.types e.2.1.2) =
      (letI := model.instructions; denoteRegion J model.types e.2.2.2)

/-- A coherent region model whose LetIter denotation is also typing-coherent. -/
abbrev IterModel (P : InstrSig τ ε) :=
  { K : CoherentRegionModel J P //
    letI := K.instructions; LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J K.types P.Instr }

/-- The discrete category of LetIter-coherent models, with small homs. -/
noncomputable abbrev iterModelCategory (P : InstrSig τ ε) : Cat.{0, 1} :=
  Cat.of (ShrinkHoms (Discrete (IterModel J P)))

/-- Compiled LetIter equations in LetIter-coherent region models. -/
noncomputable def iterRoom (P : InstrSig τ ε) : Room.{0, 0, 1} where
  Sen := IterEquation P
  Mod := iterModelCategory J P
  Sat K e :=
    let model := (ShrinkHoms.fromShrinkHoms K).as.val
    ∀ (da : IDer P.Instr Γ₀ e.1.bound e.2.1.1 e.1.result) (db : IDer P.Instr Γ₀ e.1.bound e.2.2.1 e.1.result),
      (letI := model.instructions; denote J model.types da) = (letI := model.instructions; denote J model.types db)

end Rooms

end Silmaril.Isotope.Institution.Acyclic.Native

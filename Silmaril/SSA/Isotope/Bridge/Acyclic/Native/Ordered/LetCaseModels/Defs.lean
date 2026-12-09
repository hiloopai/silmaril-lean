module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Institution.Thms
public import Silmaril.SSA.Isotope.Institution.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Institution.Reduct.Thms

/-! # LetCase ordered algebras of typed arrows

**Direction.** A comorphism from written ordered λSSA sentences to the LetCase
refinement institution (`Refinement.institution`, models: arbitrary ordered
algebras of LetCase syntax with partially ordered carriers) needs a model map
**from** every such ordered algebra **to** an ordered categorical region model.
For the packed sentence map this is obstructed (`no_packed_corridor`):
- the discrete syntax algebra (`discrete`) validates a LetCase inequality only
  between identical typed terms;
- but a join on a variable and a direct branch on it have different packed
  terms and the same arrow in every ordered region model (by native Paper
  soundness at a `J` with shared tensor comparisons).

The correctly oriented bridge goes from categorical models to algebras:
- `PosetalModel J P`: an ordered region model whose chosen hom preorder is
  antisymmetric (the restriction under which the hom order is a partial
  order, as `OrderedAlgebra` requires);
- its LetCase ordered algebra of typed arrows (`PosetalModel.arrowAlgebra`):
  the existing categorical LetCase algebra (`CoherentRegionModel.caseAlgebra`,
  carriers `J.obj (env β) ⟶ J.obj A`), ordered by the model's hom order;
- `packedPair e`: the packed LetCase sentence of a written finite-exit
  inequality; `reifiedSentence φ`: the native single-exit region inequality
  reifying a LetCase inequality;
- `casePres`: instruction signatures to presented LetCase syntax for the
  refinement institution (`LetCase.sigHom`).
-/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Acyclic (Code FiniteExit Operand)
open LambdaSSA.Region (packedExitType)

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Instruction signatures to presented LetCase syntax, for the refinement
institution. -/
def casePres : InstrSig τ ε ⥤ Refinement.PSig.{0, 0, 0} where
  obj P := Refinement.casePSig P.Instr Γ₀
  map g := LetCase.sigHom Γ₀ g
  map_id P := LetCase.sigHom_id Γ₀ P
  map_comp f g := LetCase.sigHom_comp Γ₀ f g

/-- The packed LetCase sentence of a written finite-exit inequality. -/
def packedPair (e : ExitInequality P) : Refinement.Pair (Refinement.casePSig P.Instr Γ₀) :=
  ⟨⟨e.1.vars, e.1.ctx, packedExitType (List.ofFn e.1.exits)⟩, e.2.1.encode.toLetCase, e.2.2.encode.toLetCase⟩

/-- The single-exit native region inequality reifying a LetCase inequality. -/
def reifiedSentence (φ : Refinement.Pair (Refinement.casePSig P.Instr Γ₀)) : RegionInequality P :=
  ⟨⟨φ.1.depth, φ.1.bound, 1, fun _ => φ.1.result⟩,
    ⟨(Code.ofLetCase φ.2.1.2).toSSA 0, (Code.ofLetCase φ.2.1.2).toSSA_hasType rfl⟩,
    ⟨(Code.ofLetCase φ.2.2.2).toSSA 0, (Code.ofLetCase φ.2.2.2).toSSA_hasType rfl⟩⟩

section Models

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]

/-- **A posetal ordered region model**: its chosen hom preorder is antisymmetric. -/
structure PosetalModel (P : InstrSig τ ε) where
  model : OrderedRegionModel J P
  antisymm : ∀ {X Y : C} (f g : X ⟶ Y), (model.order.ord X Y).le f g → (model.order.ord X Y).le g f → f = g

variable {J}

/-- The model's hom order, as a partial order. -/
abbrev PosetalModel.homOrder (M : PosetalModel J P) (X Y : C) : PartialOrder (X ⟶ Y) :=
  { M.model.order.ord X Y with le_antisymm := M.antisymm }

/-- Restrict a posetal model along a signature map; the order is unchanged. -/
def PosetalModel.reduct (g : P ⟶ Q) (M : PosetalModel J Q) : PosetalModel J P :=
  ⟨M.model.reduct g, M.antisymm⟩

end Models

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered

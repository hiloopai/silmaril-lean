module

public import Silmaril.Raw.SSA.Isotope.Morphism.SSAIter.Region
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Defs

/-! # Decoding the exits of the native region compiler

`SSAIter.encodeRegion` compiles a scoped native λSSA region with ordered exits
`L : Fin k → τ` to one LetIter term of the heterogeneous sum type `sumTy L`.
Nested CFGs use the inner emitter `emitCFG`, whose result type is
`coprod (sumTy L) (sumTy R)`.

- `decSum M L`: the value arrow decoding `sumTy L` into the original exit
  coproduct `labelObj M (List.ofFn L)` (the packed decoder `unpackLabel` after
  `sumTy_eq`).
- `decCFG M R L`: the decoder of the inner emitter, into the labels
  `List.ofFn (append R L)` of a CFG's entry and blocks.
- `EmitSound J M L O emit dec`: every emitted jump `emit i a` denotes the
  payload's arrow followed by the label injection, once decoded by `dec`.
-/

@[expose] public section

universe u v w h k

namespace Silmaril.Isotope.Morphism.SSAIter

open CategoryTheory CategoryTheory.Limits
open SSA.FiniteSum (sumTy append)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (labelObj labelInject labelMap unpackLabel packLabel)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote)

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]

/-- The heterogeneous sum is the packed exit type of the same family. -/
theorem sumTy_eq : {k : Nat} → (L : Fin k → τ) → sumTy L = packedExitType (List.ofFn L)
  | 0, _ => rfl
  | _ + 1, L => by rw [List.ofFn_succ, packedExitType, ← sumTy_eq]; rfl

section Value

variable {V : Type v} [Category.{h} V] [CartesianMonoidalCategory V] [HasFiniteCoproducts V]
  (M : TypeModel τ V)

/-- Decode a finite heterogeneous sum into the ordered exit coproduct. -/
noncomputable def decSum {k : Nat} (L : Fin k → τ) : M.obj (sumTy L) ⟶ labelObj M (List.ofFn L) :=
  eqToHom (congrArg M.obj (sumTy_eq L)) ≫ unpackLabel M (List.ofFn L)

/-- Encode the ordered exit coproduct as a finite heterogeneous sum. -/
noncomputable def encSum {k : Nat} (L : Fin k → τ) : labelObj M (List.ofFn L) ⟶ M.obj (sumTy L) :=
  packLabel M (List.ofFn L) ≫ eqToHom (congrArg M.obj (sumTy_eq L)).symm

/-- The empty finite sum is initial. -/
noncomputable def sumInitial (L : Fin 0 → τ) : IsInitial (M.obj (sumTy L)) :=
  M.emptyIsInitial

/-- A nonempty finite sum is the binary coproduct of its head and its tail. -/
noncomputable def sumIso {k : Nat} (L : Fin (k + 1) → τ) :
    M.obj (sumTy L) ≅ M.obj (L 0) ⨿ M.obj (sumTy (fun i => L i.succ)) :=
  M.coprodIso _ _

/-- The value arrow of the syntactic injection `inject i`. -/
noncomputable def injVal : {k : Nat} → (L : Fin k → τ) → (i : Fin k) → (M.obj (L i) ⟶ M.obj (sumTy L))
  | _ + 1, L, i => Fin.cases (motive := fun i => M.obj (L i) ⟶ M.obj (sumTy L))
      (coprod.inl ≫ (sumIso M L).inv)
      (fun j => injVal (fun j => L j.succ) j ≫ coprod.inr ≫ (sumIso M L).inv) i

/-- Decode the inner emitter `emitCFG` of a CFG with blocks `R` and exits `L`. -/
noncomputable def decCFG {blocks exits : Nat} (R : Fin blocks → τ) (L : Fin exits → τ) :
    M.obj (Silmaril.coprod (sumTy L) (sumTy R)) ⟶ labelObj M (List.ofFn (append R L)) :=
  (M.coprodIso _ _).hom ≫ coprod.desc (decSum M L ≫ labelMap M (LambdaSSA.Acyclic.FlatLetCase.ren_exit R L))
    (decSum M R ≫ labelMap M (LambdaSSA.Acyclic.FlatLetCase.ren_local R L))

end Value

section Emit

variable {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

/-- An emitter is sound for a decoder when every emitted jump, at every
context, decodes to its label injection applied to its payload. -/
def EmitSound {labels : Nat} (L : Fin labels → τ) (O : τ)
    (emit : {n : Nat} → Fin labels → LetIter.LocallyNameless.Tm Empty Φ n → LetIter.LocallyNameless.Tm Empty Φ n)
    (dec : M.obj O ⟶ labelObj M (List.ofFn L)) : Prop :=
  ∀ {m : Nat} (β : BoundCtx τ m) (i : Fin labels) (a : LetIter.LocallyNameless.Tm Empty Φ m)
    (da : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty τ) β a (L i)),
    ∃ de : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty τ) β (emit i a) O,
      denote J M de ≫ J.map dec = denote J M da ≫ J.map (labelInject M i.val (SSA.FiniteSum.at_ofFn L i))

end Emit

end Silmaril.Isotope.Morphism.SSAIter

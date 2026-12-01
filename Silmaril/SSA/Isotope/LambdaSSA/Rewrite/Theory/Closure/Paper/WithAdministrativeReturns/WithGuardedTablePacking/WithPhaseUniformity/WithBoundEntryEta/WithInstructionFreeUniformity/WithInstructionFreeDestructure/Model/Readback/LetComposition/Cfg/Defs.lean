module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Cfg.Routes.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback.Dispatcher.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.SingletonReification.PackedBody.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExactPacking.Defs

/-! # The packed local table and the ordered dispatcher of a local CFG

For a CFG with `n + 1` blocks at capture `Γ` and ordered exits `L`, write
`P = packedInputType Γ`, `Q = packedExitType (List.ofFn R)` for the local
labels and `D = packedExitType L` for the outer exits.

* The local table keeps the `n + 1` local labels of the destructured,
  once-bound entry and rows and tags only their outer exits into `D`.
* `cfgRoute` is the ordered outer-exit map `P × packed (R ++ L) → D + P × Q`:
  a local label repeats with the retained record, an outer exit returns its
  ordered tag.
* `orderedDispatch` distributes a record over an ordered sum and runs the
  ordered rows, in label-list order.
* `cfgEntryStep` and `cfgRowStep` retain the record of the entry or row,
  run its packed arrow beside it, keep `P`, and route.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

open CategoryTheory
open Paper.Extension.Singleton (ofType ofRegion packedBoundArrow diagonalArrow whiskerLeftFunctor
  whiskerRightFunctor productFst productSnd emptyIsInitial)
open Paper.Extension.Singleton.ValueCoproducts (exactCopair)
open Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback
  (dispatcherRep)
open CfgEta.TypeCategory.Retained (distributorRegion_typed)

universe u v

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

/-- Keep the first `n + 1` labels and tag every later, outer label. -/
abbrev localExits (n : Nat) : Nat → Region Φ :=
  liftLSubstN (n + 1) (fun i => .br 0 (packedExitArg i (.var 0)))

/-- The table entry: the destructured once-bound entry with tagged outer exits. -/
def tableEntry (Γ : VCtx τ) (n : Nat) (e : Region Φ) : Region Φ :=
  (e.bindBranchArguments.packInputsDestructure Γ).lsubst (localExits n)

/-- The table row of a block with parameter `A`: the destructured once-bound
block on the pair of the capture slot and the parameter, with tagged outer exits. -/
def tableBlock (Γ : VCtx τ) (n : Nat) (A : τ) (b : Region Φ) : Region Φ :=
  (Paper.PackedBody.applyPacked (b.bindBranchArguments.packInputsDestructure (A :: Γ))).lsubst (localExits n)

/-- The ordered outer-exit map beside the retained record `X`. -/
noncomputable def cfgRoute (X : τ) (K M : LCtx τ) (k : Nat) (hk : K.length = k) : Region Φ :=
  (dispatcherRep X (K ++ M) (fun i => ⟨Paper.RetainedLet.unpackBody (routed (.var 1) k i),
    Paper.RetainedLet.unpackBody_typed (routedArm_typed X K M hk i)⟩)).val

theorem cfgRoute_typed (X : τ) (K M : LCtx τ) {k : Nat} (hk : K.length = k) :
    ValueBranches [Silmaril.product X (packedExitType (K ++ M))] (cfgRoute X K M k hk : Region Φ)
      [Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))] :=
  (dispatcherRep X (K ++ M) _).property

/-- The block of the `j`th ordered local label. -/
abbrev cfgRowIndex {n : Nat} (R : Fin (n + 1) → τ) (j : Fin (List.ofFn R).length) : Fin (n + 1) :=
  ⟨j, by simpa using j.isLt⟩

omit [TypeFormers τ] [HasTy Φ τ] in
theorem cfgRowIndex_get {n : Nat} (R : Fin (n + 1) → τ) (j : Fin (List.ofFn R).length) :
    (List.ofFn R).get j = R (cfgRowIndex R j) := by
  rw [List.get_ofFn]
  rfl

/-- The `j`th ordered row, typed at its position in the ordered label list. -/
theorem cfgRow_typed {Γ : VCtx τ} {L : LCtx τ} {n : Nat} {R : Fin (n + 1) → τ} {b : Fin (n + 1) → Region Φ}
    (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) (j : Fin (List.ofFn R).length) :
    HasType ((List.ofFn R).get j :: Γ) (b (cfgRowIndex R j)) (List.ofFn R ++ L) := by
  rw [cfgRowIndex_get]
  exact hb _

variable (Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop)

/-- The ordered dispatcher: distribute the record `X` over the head summand,
run the head row, and dispatch the remaining rows in order. -/
noncomputable def orderedDispatch (X D : τ) : (K : LCtx τ) →
    (∀ i : Fin K.length, ofType Seed (Silmaril.product X (K.get i)) ⟶ ofType Seed D) →
      (ofType Seed (Silmaril.product X (packedExitType K)) ⟶ ofType Seed D)
  | [], _ => productSnd Seed X Silmaril.empty ≫ (emptyIsInitial Seed).to _
  | A :: K, rows => ofRegion Seed (distributorRegion_typed X A (packedExitType K)) ≫
      exactCopair Seed (rows ⟨0, Nat.zero_lt_succ _⟩) (orderedDispatch X D K (fun i => rows i.succ))

variable {Seed} {Γ : VCtx τ} {L : LCtx τ} {n : Nat} {R : Fin (n + 1) → τ} {e : Region Φ}
  {b : Fin (n + 1) → Region Φ}

/-- The entry step: retain the capture record `P`, run the packed entry beside
it, and route its ordered exit. -/
noncomputable abbrev cfgEntryStep (he : HasType Γ e (List.ofFn R ++ L)) :
    ofType Seed (packedInputType Γ) ⟶
      ofType Seed (Silmaril.coprod (packedExitType L)
        (Silmaril.product (packedInputType Γ) (packedExitType (List.ofFn R)))) :=
  diagonalArrow Seed (ofType Seed (packedInputType Γ)) ≫
    (whiskerLeftFunctor Seed (ofType Seed (packedInputType Γ))).map (packedBoundArrow Seed he) ≫
      ofRegion Seed (cfgRoute_typed (Φ := Φ) (packedInputType Γ) (List.ofFn R) L (List.length_ofFn (f := R)))

/-- The `j`th ordered row step: retain the row record `P × R j`, run the packed
row beside it, keep the capture record `P`, and route the row's ordered exit. -/
noncomputable abbrev cfgRowStep (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L))
    (j : Fin (List.ofFn R).length) :
    ofType Seed (Silmaril.product (packedInputType Γ) ((List.ofFn R).get j)) ⟶
      ofType Seed (Silmaril.coprod (packedExitType L)
        (Silmaril.product (packedInputType Γ) (packedExitType (List.ofFn R)))) :=
  diagonalArrow Seed (ofType Seed (packedInputType ((List.ofFn R).get j :: Γ))) ≫
    (whiskerLeftFunctor Seed (ofType Seed (packedInputType ((List.ofFn R).get j :: Γ)))).map
      (packedBoundArrow Seed (cfgRow_typed hb j)) ≫
    (whiskerRightFunctor Seed (ofType Seed (packedExitType (List.ofFn R ++ L)))).map
      (productFst Seed (packedInputType Γ) ((List.ofFn R).get j)) ≫
      ofRegion Seed (cfgRoute_typed (Φ := Φ) (packedInputType Γ) (List.ofFn R) L (List.length_ofFn (f := R)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Cfg.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition

/-! # Packed local CFGs at arbitrary captures and ordered exits

In every presentation of the least closure, a CFG `cfg e (n + 1) b` with local
labels `R` at capture `Γ` and ordered outer exits `L` packs to its local table,
and the existing guarded table-packing seed of the closure identifies that table
with one feedback loop around the ordered dispatcher of its rows. In
coordinates:

    pack (cfg R he hb) =
      cfgEntryStep he ≫ exactCopair (𝟙 D) (iterateSum (orderedDispatch P D (ofFn R) (cfgRowStep hb)))

with `P = packedInputType Γ` the captured record, `D = packedExitType L` the
ordered outer exits and `P × packedExitType (ofFn R)` the feedback state. The
entry and each row step retain their record, run the packed entry or row
beside it, keep `P`, and route a local label to the repeat summand and an
outer exit, in order, to the return summand.

Hence generation is closed under local CFGs of any arity, nested CFGs
included: the zero-block case is native CFG elimination. No semantic or
generation hypothesis is used beyond those on the entry and the rows.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

open CategoryTheory
open Paper.Extension.Singleton (ofRegion packedBoundArrow iterateSum)
open Paper.Extension.Singleton.ValueCoproducts (exactCopair)
open Paper.Extension.Singleton.Generation (Generated)
open Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback
  (packedReadbackRep)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] {pe : ε}
  (p : WithInstructionFreeUniformity.Presentation (τ := τ) (Φ := Φ) pe) {Γ : VCtx τ} {L : LCtx τ}
  {n : Nat} {R : Fin (n + 1) → τ} {e : Region Φ} {b : Fin (n + 1) → Region Φ}

theorem tableEntry_typed (he : HasType Γ e (List.ofFn R ++ L)) :
    ValueBranches [packedInputType Γ] (tableEntry Γ n e) (List.ofFn R ++ [packedExitType L]) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition.tableEntry_typed he

theorem tableBlock_typed (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) (i : Fin (n + 1)) :
    ValueBranches [R i, packedInputType Γ] (tableBlock Γ n (R i) (b i)) (List.ofFn R ++ [packedExitType L]) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition.tableBlock_typed hb i

/-- The local table at the packed input, with the tagged outer exit. -/
theorem table_typed (he : HasType Γ e (List.ofFn R ++ L)) (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) :
    ValueBranches [packedInputType Γ] (.cfg (tableEntry Γ n e) (n + 1) (fun i => tableBlock Γ n (R i) (b i)))
      [packedExitType L] :=
  .cfg R (tableEntry_typed he) (tableBlock_typed hb)

/-- A nonempty local CFG packs to its local table. -/
theorem pack_cfg_table (he : HasType Γ e (List.ofFn R ++ L)) (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) :
    packedBoundArrow p.Eqv (HasType.cfg R he hb) = ofRegion p.Eqv (table_typed he hb) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition.pack_cfg_table p he hb

/-- The guarded table-packing seed already in the closure reads the local table
back as one feedback label around the ordered captured dispatcher. -/
theorem table_eq_readback (he : HasType Γ e (List.ofFn R ++ L))
    (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) :
    ofRegion p.Eqv (table_typed he hb) =
      ofRegion p.Eqv (packedReadbackRep R (tableEntry_typed he) (tableBlock_typed hb)).property :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition.table_eq_readback p he hb

/-- A nonempty local CFG at any capture and ordered exit list is its entry
step, then the return of an outer exit or one feedback loop around the ordered
row dispatcher on the retained repeat state. -/
theorem pack_cfg (he : HasType Γ e (List.ofFn R ++ L)) (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) :
    packedBoundArrow p.Eqv (HasType.cfg R he hb) =
      cfgEntryStep he ≫ exactCopair p.Eqv (𝟙 _)
        (iterateSum p.Eqv (orderedDispatch p.Eqv (packedInputType Γ) _ (List.ofFn R) (cfgRowStep hb))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition.pack_cfg p he hb

theorem generated_orderedDispatch (X D : τ) (K : LCtx τ)
    (rows : ∀ i : Fin K.length, Paper.Extension.Singleton.ofType p.Eqv (Silmaril.product X (K.get i)) ⟶
      Paper.Extension.Singleton.ofType p.Eqv D) (g : ∀ i, Generated p.Eqv (rows i)) :
    Generated p.Eqv (orderedDispatch p.Eqv X D K rows) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition.generated_orderedDispatch p X D K rows g

/-- The ordered outer-exit map is generated. -/
theorem generated_cfgRoute (X : τ) (K M : LCtx τ) {k : Nat} (hk : K.length = k) :
    Generated p.Eqv (ofRegion p.Eqv (cfgRoute_typed (Φ := Φ) X K M hk)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition.generated_route p X K M hk

/-- Generation is closed under local CFGs of any arity at any capture and
ordered exit list, given the entry and every row. -/
theorem generated_pack_cfg {n : Nat} (R : Fin n → τ) {b : Fin n → Region Φ}
    (he : HasType Γ e (List.ofFn R ++ L)) (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L))
    (ge : Generated p.Eqv (packedBoundArrow p.Eqv he)) (gb : ∀ i, Generated p.Eqv (packedBoundArrow p.Eqv (hb i))) :
    Generated p.Eqv (packedBoundArrow p.Eqv (HasType.cfg R he hb)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition.generated_pack_cfg p R he hb ge gb

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

open Paper.Extension.Singleton.Generation (Generated)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε] (pe : ε)
  {Γ : VCtx τ} {L : LCtx τ} {e : Region Φ}

/-- The local CFG case of `Task.packedGeneration`: in the repaired closure, a
CFG of any arity has a generated packed arrow when its entry and every row do. -/
theorem generated_pack_cfg {n : Nat} (R : Fin n → τ) {b : Fin n → Region Φ}
    (he : HasType Γ e (List.ofFn R ++ L)) (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L))
    (ge : Generated (Eqv pe) (pack pe he)) (gb : ∀ i, Generated (Eqv pe) (pack pe (hb i))) :
    Generated (Eqv pe) (pack pe (HasType.cfg R he hb)) :=
  LetComposition.generated_pack_cfg (presentation pe) R he hb ge gb

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

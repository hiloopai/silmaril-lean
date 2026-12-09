module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Positional.Iter

/-! # A cyclic positional table is one LetIter loop

`Table.iter_denote`: for every positional table `p` (local back edges and
self loops included; no ranking or forward-edge check), entry block `i` and
typed LetIter entry value `da`, the LetIter denotation of the compiled loop
`p.iterD i da` is the entry value followed by the table's own native
dispatcher arrow `p.resultAt i` (an Elgot `iterate` of the native CFG step),
with the outward exit packed into `packedExitType L` in the original order.
`Table.iter_denote_unpack` is the same equation with the packing undone.

Model assumptions: a strong Elgot Freyd category
(`[Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J]`, whose
iteration is uniform for pure state changes), `[FreydCategory.CentralUnit J]`,
and a shared tensor comparison at the loop's environment and packed state
(`shared`, the condition of `contextualLoop_discard`). Both extra conditions
hold in the repaired locally small class of `ANF.Unfold.unfold_validAt_iff`.
No coherence class and no simulation hypothesis is assumed. The proof unfolds
neither loop: it conjugates the native step by the packing isomorphism
(`ElgotFreydCategory.pure_uniformity`).

Scope: the entry value is a LetIter term. `Table.toSSA_denote` relates
`p.resultAt` to `denoteRegion` of the original ΛSSA table region under
`RegionTypingCoherent`; joining the two needs a term-level comparison of the
entry operand's LetIter and ΛSSA denotations, which is not stated here.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Positional

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (packLabel unpackLabel)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote envObj)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

universe u v w h k w'

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ]
  {ν : Type w'} [DecidableEq ν] {Γ : Isotope.Ctx ν τ}
  {L : LCtx τ} {n : Nat}

omit [FreydCategory.CentralUnit J] in
/-- `injD i hi d` denotes `d` followed by the packed injection at position `i`. -/
theorem Iter.injD_denote {m : Nat} {β : BoundCtx τ m} {a : ITm ν Φ m} {L' : List τ} (i : Nat) {A : τ}
    (hi : At L' i A) (d : IDer Φ Γ β a A) :
    denote J M (Iter.injD i hi d) =
      denote J M d ≫ J.map (LambdaSSA.Semantics.Categorical.packedLabelInject M i hi) :=
  Iter.denote_injD J M i hi d

theorem Table.iter_denote (p : Table Φ L n) (i : Fin n) {m : Nat}
    {β : BoundCtx τ m} {a : ITm ν Φ m} (da : IDer Φ Γ β a (p.types i))
    (shared : ∃ e : J.obj (envObj M Γ β) ⊗ J.obj (M.obj (packedExitType (List.ofFn p.types))) =
        J.obj (envObj M Γ β ⊗ M.obj (packedExitType (List.ofFn p.types))),
      Functor.StrongPremonoidal.tensorIso (J := J) _ _ = eqToIso e) :
    denote J M (p.iterD i da) = denote J M da ≫ p.resultAt J M i ≫ J.map (packLabel M L) :=
  p.iter_denote_proof J M i da shared

theorem Table.iter_denote_unpack (p : Table Φ L n) (i : Fin n) {m : Nat}
    {β : BoundCtx τ m} {a : ITm ν Φ m} (da : IDer Φ Γ β a (p.types i))
    (shared : ∃ e : J.obj (envObj M Γ β) ⊗ J.obj (M.obj (packedExitType (List.ofFn p.types))) =
        J.obj (envObj M Γ β ⊗ M.obj (packedExitType (List.ofFn p.types))),
      Functor.StrongPremonoidal.tensorIso (J := J) _ _ = eqToIso e) :
    denote J M (p.iterD i da) ≫ J.map (unpackLabel M L) = denote J M da ≫ p.resultAt J M i := by
  rw [p.iter_denote J M i da shared, Category.assoc, Category.assoc, ← J.map_comp,
    LambdaSSA.Semantics.Categorical.packLabel_unpackLabel, J.map_id, Category.comp_id]

end Silmaril.Isotope.LambdaSSA.Acyclic.Positional

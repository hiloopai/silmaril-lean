module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Region.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Categorical.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Categorical.Realization.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Region

/-! # The original λSSA table region is its compiled LetIter loop

`Table.toSSA_denote_iter`: for every positional table `p`, cycles included,
entry block `i` and exact LetCase entry operand `a`, the categorical λSSA
denotation of the original region `p.toSSA i a` (a `.cfg` whose blocks are
the table's own blocks) is the LetIter denotation of the compiled loop
`p.iterD i (embedD a.2)`, after the context comparison `contextMap` and before
decoding the packed exit into the original ordered exit coproduct.

Model assumptions: a strong Elgot Freyd model with
`[FreydCategory.CentralUnit J]` and `[RegionTypingCoherent J M]` (the
assumptions of `Table.toSSA_denote`), plus a shared tensor comparison at the
loop environment and packed state (`shared`, as in `Table.iter_denote`).
The proof composes `Table.toSSA_denote`, `operandDenotes`, `denote_embedD`
and `Table.iter_denote_unpack`. Region coherence makes the operand's
structural denotation unique by comparing singleton jumps.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Positional

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (RegionTypingCoherent denoteRegion unpackLabel)
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj)
open Iter (embedD)

universe u v w h k

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  {L : LCtx τ} {n : Nat}

omit [FreydCategory.CentralUnit J] [RegionTypingCoherent (Φ := Φ) J M] in
/-- Including LetCase typing into LetIter preserves the denotation. -/
theorem Iter.embedD_denote {ν : Type} [DecidableEq ν] {Γ : Isotope.Ctx ν τ} {m : Nat}
    {β : BoundCtx τ m} {t : LetCase.LocallyNameless.Tm ν Φ m} {A : τ}
    (d : LetCase.LocallyNameless.Derivation Φ Γ β t A) :
    LetIter.Semantics.Categorical.denote J M (embedD d) = LetCase.Semantics.Categorical.denote J M d :=
  Iter.denote_embedD J M d

theorem Table.toSSA_denote_iter (p : Table Φ L n) (i : Fin n) {d : Nat} {β : BoundCtx τ d}
    (a : Operand Φ β (p.types i))
    (shared : ∃ e : J.obj (envObj M (Ctx.nil : Ctx Empty τ) β) ⊗
          J.obj (M.obj (packedExitType (List.ofFn p.types))) =
        J.obj (envObj M (Ctx.nil : Ctx Empty τ) β ⊗ M.obj (packedExitType (List.ofFn p.types))),
      Functor.StrongPremonoidal.tensorIso (J := J) _ _ = eqToIso e) :
    denoteRegion J M (p.toSSA_hasType i a) =
      J.map (contextMap M β) ≫ LetIter.Semantics.Categorical.denote J M (p.iterD i (embedD a.2)) ≫
        J.map (unpackLabel M L) :=
  p.toSSA_denote_iter_proof J M i a shared

end Silmaril.Isotope.LambdaSSA.Acyclic.Positional
